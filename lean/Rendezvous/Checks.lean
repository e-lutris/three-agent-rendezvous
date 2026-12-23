import Rendezvous.Statements

/-!
# Checks of the definitions

The results of the paper do not depend on this file. It tests the definitions on small
examples: the map is the printed one, `NoGain` fails where it should, treewidth has the
expected value, and a behaviour that signals is rejected.
-/

open Finset
open scoped BigOperators

namespace Rendezvous.Checks

/-! ## The map, and fact (F) of Section 3 -/
example : ∀ i : Fin 7, M7.N i = ![{0,1,3},{0,2,6},{1,5,6},{0,4,5},{3,4,6},{2,3,5},{1,2,4}] i := by decide
example : ∀ i j : Fin 7, j ∈ M7.N i ↔ (i.val+j.val)%7 ∈ ({0,1,3}:Finset ℕ) := by decide
example : (∀ a : Fin 7, #{x | a ∈ M7.N x} = 3) ∧ (∀ x y : Fin 7, x ≠ y → #(M7.N x ∩ M7.N y) = 1) ∧
  (∀ a b : Fin 7, a ≠ b → #{x | a ∈ M7.N x ∧ b ∈ M7.N x} = 1) := by decide
example : ∀ i j : Fin 7, ((true,j) ∈ heawood.N (false,i) ↔ j ∈ M7.N i) ∧ ((false,i) ∈ heawood.N (true,j) ↔ j ∈ M7.N i)
  ∧ (false,j) ∉ heawood.N (false,i) ∧ (true,j) ∉ heawood.N (true,i) := by decide

/-! ## Scores computed by hand

Three identical agents whose move takes five values with fibres 2, 1, 1, 2, 1 meet in
8 + 1 + 1 + 8 + 1 = 19 cases under the free rule and never under the distinct rule. -/

example : detScore .free (fun _ : Fin 3 => Fano.third) = 19 := by decide +kernel
example : detScore .distinct (fun _ : Fin 3 => Fano.third) = 0 := by decide +kernel
example : #{x : Fin 3 → Fin 7 | Rule.free.Allows x} = 343 := by decide +kernel

/-! ## `NoGain` is false where there is a gain -/

theorem not_noGain : ¬ NoGain 3 M7.N := by
  intro h
  obtain ⟨P, hq, hlt⟩ := quantum_advantage
  obtain ⟨Q, hQ, hle⟩ := NoGain.quantum h .distinct P hq
  have := hlt Q hQ
  unfold winProb at this
  rw [card_starts] at this
  have h2 : (0:ℝ) < ((210:ℕ):ℝ) := by norm_num
  rw [div_lt_div_iff_of_pos_right h2] at this
  linarith

theorem not_noGain_heawood : ¬ NoGain 3 heawood.N := by
  intro h
  obtain ⟨P, hq, hs⟩ := corollary1_quantum
  obtain ⟨Q, hQ, hle⟩ := NoGain.quantum h .distinct P hq
  have := corollary1_classical.2 ⟨Q, hQ, rfl⟩
  have h6 : (7 : ℝ) / 5 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [hs] at hle; linarith

-- so the hypotheses of Propositions 1 and 2 fail for `M7`
example : ¬ TreewidthLE (intersectionGraph M7.N) 2 := fun h => not_noGain (proposition1 (by norm_num) M7 h)
example : ¬ (moveGraph M7.N).IsAcyclic := fun h => not_noGain (proposition2 (by norm_num) M7 h)

/-! ## The three classes contain a common behaviour -/

example : IsClassical M7.N .distinct (det Fano.best) ∧ IsQuantum M7.N .distinct (det Fano.best) ∧
    IsNoSignalling M7.N .distinct (det Fano.best) :=
  have h := isClassical_det .distinct Fano.best_legal
  ⟨h, h.isQuantum, h.isQuantum.isNoSignalling⟩

/-! ## Treewidth -/

def edge : SimpleGraph (Fin 2) := ⊤
example : ¬ TreewidthLE edge 0 := by
  rintro ⟨D, hD⟩
  obtain ⟨i, h0, h1⟩ := D.edge_mem 0 1 (by simp [edge])
  have : #({0,1} : Finset (Fin 2)) ≤ #(D.bag i) := card_le_card (by intro x; simp; rintro (rfl|rfl) <;> assumption)
  have := hD i; simp at *; omega

/-- A complete graph on `n` vertices has treewidth `n - 1`. -/
theorem treewidth_complete {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (h : ∀ x y, x ≠ y → G.Adj x y) (k : ℕ) :
    TreewidthLE G k ↔ n ≤ k + 1 := by
  constructor
  · rintro ⟨D, hD⟩
    haveI := D.fintype
    haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, -, hi⟩ := clique_bag D univ (fun _ _ _ _ => mem_univ _) univ ⟨0, mem_univ _⟩ (fun x _ y _ => by
      by_cases hxy : x = y
      · subst hxy; obtain ⟨i, hi⟩ := D.vertex_mem x; exact ⟨i, mem_univ _, hi, hi⟩
      · obtain ⟨i, hi⟩ := D.edge_mem x y (h x y hxy); exact ⟨i, mem_univ _, hi⟩)
    have := card_le_card hi; have := hD i; simp at *; omega
  · intro hk
    exact treewidthLE_of_sequence 0 (fun _ => univ) (by simpa using hk) (by simp) (by simp) (by simp)

/-- The intersection graph of `M7` has treewidth 6. -/
theorem treewidth_M7 (k : ℕ) : TreewidthLE (intersectionGraph M7.N) k ↔ 6 ≤ k := by
  rw [treewidth_complete (by norm_num) (intersectionGraph M7.N) (by
    have : ∀ x y : Fin 7, x ≠ y → (M7.N x ∩ M7.N y).Nonempty := by decide
    exact fun x y h => ⟨h, this x y h⟩)]; omega
example : NoGain 7 M7.N := proposition1 (by norm_num) M7 ((treewidth_M7 _).2 le_rfl)

/-! ## Corollary 2 on concrete maps -/

def C5 : RMap (Fin 5) := ⟨fun u => {u+1, u-1}, by decide, by decide⟩
example : NoGain 3 C5.N := corollary2_cycle (by norm_num) le_rfl C5 (by
  intro u v; rw [SimpleGraph.cycleGraph_adj]; revert u v; decide)
def P4 : RMap (Fin 4) := ⟨![{0,1},{0,2},{1,3,2},{2}], by decide, by decide⟩
example : NoGain 3 P4.N := corollary2_path le_rfl P4 (by
  intro u v; rw [SimpleGraph.pathGraph_adj]; revert u v; decide)

/-! ## A behaviour that signals is not no-signalling -/

def full : Fin 2 → Finset (Fin 2) := fun _ => univ
def sig : Behaviour 2 (Fin 2) (Fin 2) := fun x a => if a = ![x 1, x 1] then 1 else 0
example : ¬ IsNoSignalling full .free sig := by
  intro h
  have := h.marginal {0} ![0,0] ![0,1] trivial trivial (by simp) ![0,0]
  simp [sig, Finset.sum_filter, Fintype.sum_eq_single] at this

/-! ## Decimal values printed in the paper -/

example : (317/45 : ℝ)/210 = 317/9450 := by norm_num
example : (7.0448:ℝ) < (38+8*√2)/7 ∧ (38+8*√2)/7 < 7.0449 ∧ (0.033546:ℝ) < (19+4*√2)/735 ∧ (19+4*√2)/735 < 0.033547
   ∧ (14.0896:ℝ) < 2*((38+8*√2)/7) ∧ 2*((38+8*√2)/7) < 14.0897 := by
  have a : (1.41421:ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : √2 < (1.41422:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
end Rendezvous.Checks
