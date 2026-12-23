import Rendezvous.Defs

/-!
# Quantum behaviours

`IsQuantum.isNoSignalling`: every quantum behaviour is no-signalling. This is what lets the
statements about no-signalling strategies speak about entanglement.
-/

open Finset Matrix
open scoped BigOperators ComplexOrder

set_option linter.unusedSectionVars false

namespace Rendezvous

variable {r : ℕ} {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

section Tensor
variable {d : Fin r → ℕ}

theorem tensor_mul (B C : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    tensor B * tensor C = tensor fun i => B i * C i := by
  ext p q
  simp only [tensor, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun x _ => prod_mul_distrib.symm

theorem tensor_conjTranspose (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (tensor B)ᴴ = tensor fun i => (B i)ᴴ := by
  ext p q
  simp [tensor, Matrix.conjTranspose_apply]

theorem tensor_one : tensor (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) = 1 := by
  ext p q
  simp only [tensor, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Summing one factor over the outcomes in `t i`, for every agent `i`. -/
theorem sum_tensor (B : ∀ i, A → Matrix (Fin (d i)) (Fin (d i)) ℂ) (t : Fin r → Finset A) :
    ∑ a ∈ Fintype.piFinset t, tensor (fun i => B i (a i)) =
      tensor fun i => ∑ b ∈ t i, B i b := by
  ext p q
  simp only [tensor, Matrix.sum_apply]
  exact (Finset.prod_univ_sum t fun i b => B i b (p i) (q i)).symm

/-- The trace of a product of two positive matrices is nonnegative. -/
theorem trace_nonneg {n : Type*} [Fintype n] [DecidableEq n] {B C : Matrix n n ℂ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) : 0 ≤ (B * C).trace := by
  obtain ⟨S, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.1 hB
  obtain ⟨T, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.1 hC
  have : (Sᴴ * S * (Tᴴ * T)).trace = ((S * Tᴴ)ᴴ * (S * Tᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = ((Sᴴ * S * Tᴴ) * T).trace := by simp only [Matrix.mul_assoc]
      _ = (T * (Sᴴ * S * Tᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [this]
  unfold Matrix.trace
  refine sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact sum_nonneg fun j _ => by
    rw [Matrix.conjTranspose_apply]; exact star_mul_self_nonneg _

theorem tensor_posSemidef {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hB : ∀ i, (B i).PosSemidef) : (tensor B).PosSemidef := by
  choose S hS using fun i => Matrix.posSemidef_iff_eq_transpose_mul_self.1 (hB i)
  have : tensor B = (tensor S)ᴴ * tensor S := by
    rw [tensor_conjTranspose, tensor_mul]; exact congrArg tensor (funext hS)
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _

end Tensor

variable {N : X → Finset A}

theorem QuantumStrategy.born_nonneg (Q : QuantumStrategy r N) (x a) : 0 ≤ Q.born x a :=
  trace_nonneg Q.state_pos (tensor_posSemidef fun i => Q.meas_pos i _ _)

theorem QuantumStrategy.born_sum (Q : QuantumStrategy r N) (x : Fin r → X)
    (t : Fin r → Finset A) : ∑ a ∈ Fintype.piFinset t, Q.born x a =
      (Q.ρ * tensor fun i => ∑ b ∈ t i, Q.M i (x i) b).trace := by
  unfold QuantumStrategy.born
  rw [← sum_tensor, Matrix.mul_sum, Matrix.trace_sum]

/-- The joint distribution of the moves of the agents in `S` depends only on their starts. -/
theorem QuantumStrategy.born_marginal (Q : QuantumStrategy r N) (S : Finset (Fin r))
    (x y : Fin r → X) (hxy : ∀ i ∈ S, x i = y i) (b : Fin r → A) :
    (∑ a : Fin r → A with ∀ i ∈ S, a i = b i, Q.born x a) =
      ∑ a : Fin r → A with ∀ i ∈ S, a i = b i, Q.born y a := by
  have e : (univ.filter fun a : Fin r → A => ∀ i ∈ S, a i = b i) =
      Fintype.piFinset fun i => if i ∈ S then {b i} else univ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h]
  rw [e, Q.born_sum, Q.born_sum]
  suffices h : (fun i => ∑ c ∈ if i ∈ S then {b i} else univ, Q.M i (x i) c) =
      fun i => ∑ c ∈ if i ∈ S then {b i} else univ, Q.M i (y i) c by rw [h]
  funext i
  by_cases h : i ∈ S
  · simp [h, hxy i h]
  · simp [h, Q.meas_sum]

/-- **Every quantum behaviour is no-signalling.** -/
theorem IsQuantum.isNoSignalling {R : Rule} {P : Behaviour r X A} (hP : IsQuantum N R P) :
    IsNoSignalling N R P := by
  obtain ⟨Q, hQ⟩ := hP
  constructor
  · intro x hx a
    have := Q.born_nonneg x a
    rw [← hQ x hx a] at this
    exact_mod_cast this
  · intro x hx
    have : ((∑ a, P x a : ℝ) : ℂ) = 1 := by
      push_cast
      rw [sum_congr rfl fun a _ => hQ x hx a, ← Fintype.piFinset_univ, Q.born_sum]
      simp only [Q.meas_sum, tensor_one, Matrix.mul_one, Q.state_trace]
    exact_mod_cast this
  · intro x hx a ha i
    by_contra hi
    refine ha ?_
    have : (P x a : ℂ) = 0 := by
      rw [hQ x hx a]
      unfold QuantumStrategy.born
      have : (tensor fun i => Q.M i (x i) (a i)) = 0 := by
        ext p q
        refine prod_eq_zero (mem_univ i) ?_
        change Q.M i (x i) (a i) (p i) (q i) = 0
        rw [Q.meas_legal i _ _ hi]; rfl
      rw [this, Matrix.mul_zero, Matrix.trace_zero]
    exact_mod_cast this
  · intro S x y hx hy hxy b
    have := Q.born_marginal S x y hxy b
    rw [sum_congr rfl fun a _ => (hQ x hx a).symm, sum_congr rfl fun a _ => (hQ y hy a).symm]
      at this
    exact_mod_cast this

/-! ## Two agents with a shared pure state and a deterministic third agent -/

/-- Real data for a strategy in which agents 1 and 2 use the same projective measurements
`E x a` on two three-level systems in the pure state `ψ`, and agent 3 moves from `x` to
`g x`. -/
structure PairData (N : X → Finset A) where
  /-- The amplitudes of the state. -/
  ψ : Fin 3 → Fin 3 → ℝ
  /-- The projections. -/
  E : X → A → Matrix (Fin 3) (Fin 3) ℝ
  /-- The moves of agent 3. -/
  g : X → A
  norm : ∑ i, ∑ j, ψ i j * ψ i j = 1
  symm : ∀ x a, (E x a)ᵀ = E x a
  idem : ∀ x a, E x a * E x a = E x a
  total : ∀ x, ∑ a, E x a = 1
  legal : ∀ x a, a ∉ N x → E x a = 0
  third : ∀ x, g x ∈ N x

namespace PairData
variable (D : PairData N)

/-- The probability that agents 1 and 2 move from `x, y` to `a, b`. -/
def pair (x y : X) (a b : A) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, D.ψ i j * D.ψ k l * (D.E x a k i * D.E y b l j)

/-- The behaviour of the three agents. -/
def behaviour : Behaviour 3 X A := fun x a =>
  if a 2 = D.g (x 2) then D.pair (x 0) (x 1) (a 0) (a 1) else 0

/-- The dimensions 3, 3, 1. -/
def dims : Fin 3 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 1

/-- Pairs of basis vectors, as basis vectors of the three systems. -/
def idx : (Fin 3 × Fin 3) ≃ (∀ i, Fin (dims i)) where
  toFun p := fun
    | 0 => p.1
    | 1 => p.2
    | 2 => (0 : Fin 1)
  invFun p := (p 0, p 1)
  left_inv _ := rfl
  right_inv p := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact (Subsingleton.elim (α := Fin 1) _ _)

/-- The amplitudes as a vector on the three systems. -/
def vec (p : ∀ i, Fin (dims i)) : ℂ := (D.ψ (p 0) (p 1) : ℂ)

/-- The measurement operators of the three agents. -/
def meas : ∀ i : Fin 3, X → A → Matrix (Fin (dims i)) (Fin (dims i)) ℂ
  | 0 => fun x a => (D.E x a).map (fun t : ℝ => (t : ℂ))
  | 1 => fun x a => (D.E x a).map (fun t : ℝ => (t : ℂ))
  | 2 => fun x a => if a = D.g x then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0

theorem E_pos (x : X) (a : A) : ((D.E x a).map (fun t : ℝ => (t : ℂ))).PosSemidef := by
  have : (D.E x a).map (fun t : ℝ => (t : ℂ)) =
      ((D.E x a).map (fun t : ℝ => (t : ℂ)))ᴴ * (D.E x a).map (fun t : ℝ => (t : ℂ)) := by
    ext i j
    have h1 := congrFun (congrFun (D.idem x a) i) j
    rw [Matrix.mul_apply] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [← h1]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    have h2 := congrFun (congrFun (D.symm x a) i) k
    rw [Matrix.transpose_apply] at h2
    rw [h2]; simp
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The quantum strategy given by the data. -/
def strategy : QuantumStrategy 3 N where
  dim := dims
  ρ := Matrix.of fun p q => D.vec p * star (D.vec q)
  M := D.meas
  state_pos := by
    have : (Matrix.of fun p q => D.vec p * star (D.vec q)) =
        (Matrix.of fun (_ : Unit) p => star (D.vec p))ᴴ *
          (Matrix.of fun (_ : Unit) p => star (D.vec p)) := by
      ext p q; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
  state_trace := by
    unfold Matrix.trace
    rw [← idx.sum_comp, Fintype.sum_prod_type]
    have := D.norm
    have h : ((∑ i, ∑ j, D.ψ i j * D.ψ i j : ℝ) : ℂ) = 1 := by rw [this]; simp
    push_cast at h
    rw [← h]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.of_apply, vec, Complex.star_def, Complex.conj_ofReal]
    rfl
  meas_pos i x a := by
    match i with
    | 0 => exact D.E_pos x a
    | 1 => exact D.E_pos x a
    | 2 =>
      change (if a = D.g x then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0).PosSemidef
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
  meas_sum i x := by
    have hE : ∑ a, (D.E x a).map (fun t : ℝ => (t : ℂ)) = 1 := by
      ext i j
      have := congrFun (congrFun (D.total x) i) j
      rw [Matrix.sum_apply] at this ⊢
      simp only [Matrix.map_apply]
      rw [← Complex.ofReal_sum, this]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    match i with
    | 0 => exact hE
    | 1 => exact hE
    | 2 =>
      change ∑ a, (if a = D.g x then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) = 1
      simp
  meas_legal i x a ha := by
    have hE : (D.E x a).map (fun t : ℝ => (t : ℂ)) = 0 := by
      rw [D.legal x a ha]; ext i j; simp
    match i with
    | 0 => exact hE
    | 1 => exact hE
    | 2 =>
      change (if a = D.g x then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) = 0
      rw [if_neg]; rintro rfl; exact ha (D.third x)

theorem realizes (R : Rule) : D.strategy.Realizes R D.behaviour := by
  intro x _ a
  unfold QuantumStrategy.born Matrix.trace behaviour
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  change _ = ∑ p : ∀ i, Fin (dims i), ∑ q : ∀ i, Fin (dims i),
    D.vec p * star (D.vec q) * ∏ i, D.meas i (x i) (a i) (q i) (p i)
  rw [← idx.sum_comp]
  simp_rw [← idx.sum_comp (fun q => D.vec _ * star (D.vec q) * _), Fintype.sum_prod_type,
    Fin.prod_univ_three]
  by_cases h : a 2 = D.g (x 2)
  · rw [if_pos h]
    unfold pair
    push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    have h2 : D.meas 2 (x 2) (a 2) (idx (k, l) 2) (idx (i, j) 2) = 1 := by
      change (if a 2 = D.g (x 2) then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) 0 0 = 1
      rw [if_pos h]; rfl
    rw [h2]
    change _ = (D.ψ i j : ℂ) * star (D.ψ k l : ℂ) *
      ((D.E (x 0) (a 0) k i : ℂ) * (D.E (x 1) (a 1) l j : ℂ) * 1)
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  · rw [if_neg h]
    symm
    push_cast
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ =>
      sum_eq_zero fun l _ => ?_
    have h2 : D.meas 2 (x 2) (a 2) (idx (k, l) 2) (idx (i, j) 2) = 0 := by
      change (if a 2 = D.g (x 2) then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) 0 0 = 0
      rw [if_neg h]; rfl
    rw [h2]; simp

/-- The score under the distinct rule. -/
theorem score_eq : score .distinct D.behaviour =
    ∑ x : Fin 3 → X with Function.Injective x,
      D.pair (x 0) (x 1) (D.g (x 2)) (D.g (x 2)) := by
  unfold score behaviour
  refine sum_congr rfl fun x _ => ?_
  simp

theorem pair_eq_zero_left {x y : X} {a b : A} (h : a ∉ N x) : D.pair x y a b = 0 := by
  unfold pair; rw [D.legal x a h]; simp

theorem pair_eq_zero_right {x y : X} {a b : A} (h : b ∉ N y) : D.pair x y a b = 0 := by
  unfold pair; rw [D.legal y b h]; simp

end PairData

end Rendezvous
