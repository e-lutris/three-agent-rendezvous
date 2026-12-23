import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Definitions

These are the definitions of Sections 2, 7, 8 (`IsOneClassical`) and 9 (`winProbOf`) of the
paper, so this is the file to compare with the text. The theorems in `Statements.lean` use them together with the map
`M7` (`Fano.lean`), its double (`Heawood.lean`), the family `Fano.data`
(`Theorem1.lean`), the biased starts (`Biased.lean`), the predicate `TwoEntangled` (`Statements.lean`) and the cycle and
path graphs of mathlib.

A task is given by a function `N : X → Finset A`. An agent who starts at `x` may
move to any element of `N x`. For a map in the sense of the paper, `X = A` is the
set of vertices and `N` is symmetric (`RMap` below).
-/

open Finset Matrix
open scoped BigOperators ComplexOrder

namespace Rendezvous

/-- A map: a graph on `V`, possibly with loops, given by its neighbourhoods.
A loop at `v` means `v ∈ N v`. Every vertex has at least one possible move. -/
structure RMap (V : Type*) where
  /-- The vertices reachable from a vertex in one move. -/
  N : V → Finset V
  symm : ∀ u v, v ∈ N u → u ∈ N v
  nonempty : ∀ v, (N v).Nonempty

/-- The two rules for the starting positions. -/
inductive Rule
  /-- The starting positions are independent. Equal starts are possible. -/
  | free
  /-- The starting positions are pairwise distinct. -/
  | distinct
  deriving DecidableEq

/-- The starting tuples that a rule allows. All allowed tuples are equally likely. -/
def Rule.Allows {r : ℕ} {X : Type*} : Rule → (Fin r → X) → Prop
  | .free, _ => True
  | .distinct, x => Function.Injective x

instance {r : ℕ} {X : Type*} [DecidableEq X] (R : Rule) :
    DecidablePred (R.Allows : (Fin r → X) → Prop) := fun x => by
  cases R
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (Function.Injective x))

/-- `P x a` is the probability that the agents move to `a` when they start at `x`. -/
abbrev Behaviour (r : ℕ) (X A : Type*) := (Fin r → X) → (Fin r → A) → ℝ

section
variable {r : ℕ} {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- The score: the sum, over the allowed starting tuples and over the destinations `a`,
of the probability that all agents move to `a`. -/
def score (R : Rule) (P : Behaviour r X A) : ℝ :=
  ∑ x : Fin r → X with R.Allows x, ∑ a : A, P x fun _ => a

/-- The winning probability: the score divided by the number of allowed starting tuples. -/
noncomputable def winProb (R : Rule) (P : Behaviour r X A) : ℝ :=
  score R P / #{x : Fin r → X | R.Allows x}

/-- The winning probability when the starting tuple has the distribution `μ`. -/
def winProbOf (μ : (Fin r → X) → ℝ) (P : Behaviour r X A) : ℝ :=
  ∑ x, μ x * ∑ a : A, P x fun _ => a

/-- A classical behaviour: a mixture of deterministic strategies `f`, in which agent `i`
moves from `x` to `f i x`. Only legal strategies have positive weight. -/
def IsClassical (N : X → Finset A) (R : Rule) (P : Behaviour r X A) : Prop :=
  ∃ w : (Fin r → X → A) → ℝ,
    (∀ f, 0 ≤ w f) ∧ ∑ f, w f = 1 ∧
    (∀ f, w f ≠ 0 → ∀ i x, f i x ∈ N x) ∧
    ∀ x, R.Allows x → ∀ a, P x a = ∑ f, if (fun i => f i (x i)) = a then w f else 0

/-- A no-signalling behaviour. For every allowed starting tuple it is a probability
distribution on legal moves, and the joint distribution of the moves of any set `S` of
agents is the same for any two allowed tuples that agree on `S`. -/
structure IsNoSignalling (N : X → Finset A) (R : Rule) (P : Behaviour r X A) : Prop where
  nonneg : ∀ x, R.Allows x → ∀ a, 0 ≤ P x a
  total : ∀ x, R.Allows x → ∑ a, P x a = 1
  legal : ∀ x, R.Allows x → ∀ a, P x a ≠ 0 → ∀ i, a i ∈ N (x i)
  marginal : ∀ (S : Finset (Fin r)) (x y : Fin r → X), R.Allows x → R.Allows y →
    (∀ i ∈ S, x i = y i) → ∀ b : Fin r → A,
      (∑ a : Fin r → A with ∀ i ∈ S, a i = b i, P x a) =
        ∑ a : Fin r → A with ∀ i ∈ S, a i = b i, P y a

/-- The tensor product of one matrix for each agent. -/
noncomputable def tensor {d : Fin r → ℕ} (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ :=
  fun p q => ∏ i, B i (p i) (q i)

/-- A quantum strategy. The agents share a density matrix `ρ` on a tensor product of
finite-dimensional spaces. Agent `i`, starting at `x`, performs the measurement with
positive operators `M i x a` and moves to the outcome `a`. -/
structure QuantumStrategy (r : ℕ) (N : X → Finset A) where
  /-- The dimension of the system of each agent. -/
  dim : Fin r → ℕ
  /-- The shared state. -/
  ρ : Matrix (∀ i, Fin (dim i)) (∀ i, Fin (dim i)) ℂ
  /-- The measurement operators. -/
  M : ∀ i, X → A → Matrix (Fin (dim i)) (Fin (dim i)) ℂ
  state_pos : ρ.PosSemidef
  state_trace : ρ.trace = 1
  meas_pos : ∀ i x a, (M i x a).PosSemidef
  meas_sum : ∀ i x, ∑ a, M i x a = 1
  meas_legal : ∀ i x a, a ∉ N x → M i x a = 0

/-- The Born rule. -/
noncomputable def QuantumStrategy.born {N : X → Finset A} (Q : QuantumStrategy r N)
    (x : Fin r → X) (a : Fin r → A) : ℂ :=
  (Q.ρ * tensor fun i => Q.M i (x i) (a i)).trace

/-- `Q` produces the behaviour `P` on the allowed starting tuples. -/
def QuantumStrategy.Realizes {N : X → Finset A} (Q : QuantumStrategy r N) (R : Rule)
    (P : Behaviour r X A) : Prop :=
  ∀ x, R.Allows x → ∀ a, (P x a : ℂ) = Q.born x a

/-- A quantum behaviour. -/
def IsQuantum (N : X → Finset A) (R : Rule) (P : Behaviour r X A) : Prop :=
  ∃ Q : QuantumStrategy r N, Q.Realizes R P

/-- A behaviour in which one agent is classical. It is a mixture of quantum strategies, and in
each of them some agent has a system of dimension 1, which carries no information. The state of
the other agents and their measurements are arbitrary. -/
def IsOneClassical (N : X → Finset A) (R : Rule) (P : Behaviour r X A) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (Q : Fin n → QuantumStrategy r N),
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ∃ i, (Q j).dim i = 1) ∧
    ∀ x, R.Allows x → ∀ a, (P x a : ℂ) = ∑ j, (w j : ℂ) * (Q j).born x a

/-- All entries of the state and of the measurement operators are real. -/
def QuantumStrategy.IsReal {N : X → Finset A} (Q : QuantumStrategy r N) : Prop :=
  (∀ p q, (Q.ρ p q).im = 0) ∧ ∀ i x a p q, (Q.M i x a p q).im = 0

/-- `r` agents gain nothing: under both rules, no no-signalling behaviour has a higher score
than the best classical behaviour. -/
def NoGain (r : ℕ) (N : X → Finset A) : Prop :=
  ∀ (R : Rule) (P : Behaviour r X A), IsNoSignalling N R P →
    ∃ Q : Behaviour r X A, IsClassical N R Q ∧ score R P ≤ score R Q

/-- The intersection graph: two different starts are joined when they have a common
destination. -/
def intersectionGraph (N : X → Finset A) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (N x ∩ N y).Nonempty
  symm _ _ h := ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless _ h := h.1 rfl

/-- The bipartite graph with an edge between the start `x` and the destination `a`
for every `a ∈ N x`. -/
def moveGraph (N : X → Finset A) : SimpleGraph (X ⊕ A) where
  Adj
    | .inl x, .inr a => a ∈ N x
    | .inr a, .inl x => a ∈ N x
    | _, _ => False
  symm u v h := by cases u <;> cases v <;> simp_all
  loopless u h := by cases u <;> simp_all

end

/-- A tree decomposition of the graph `G`: a finite tree `T` with a bag at every node, such
that every vertex and every edge of `G` lies in some bag, and the nodes whose bags contain
a given vertex form a connected part of the tree. -/
structure TreeDecomposition {X : Type*} (G : SimpleGraph X) where
  /-- The nodes of the tree. -/
  Node : Type
  [fintype : Fintype Node]
  /-- The tree. -/
  T : SimpleGraph Node
  isTree : T.IsTree
  /-- The bags. -/
  bag : Node → Finset X
  vertex_mem : ∀ x, ∃ i, x ∈ bag i
  edge_mem : ∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
  connected : ∀ x, (T.induce {i | x ∈ bag i}).Preconnected

/-- `G` has treewidth at most `k`: some tree decomposition has bags of at most `k + 1`
vertices. -/
def TreewidthLE {X : Type*} (G : SimpleGraph X) (k : ℕ) : Prop :=
  ∃ D : TreeDecomposition G, ∀ i, #(D.bag i) ≤ k + 1

end Rendezvous
