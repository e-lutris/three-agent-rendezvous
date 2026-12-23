import Rendezvous.Classical
import Rendezvous.Quantum

/-!
# Classical behaviours are quantum

A shared random variable is a diagonal density matrix, and a deterministic answer is a
diagonal measurement. This confirms that the definition of a quantum behaviour is not too
narrow. With `IsQuantum.isNoSignalling` it gives the inclusions stated in Section 2.
-/

open Finset Matrix
open scoped BigOperators ComplexOrder

namespace Rendezvous

variable {r : ℕ} {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

theorem diagonal_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {v : n → ℝ}
    (hv : ∀ i, 0 ≤ v i) : (Matrix.diagonal fun i => (v i : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i; exact_mod_cast hv i

theorem IsClassical.isQuantum {N : X → Finset A} {R : Rule} {P : Behaviour r X A}
    (hP : IsClassical N R P) : IsQuantum N R P := by
  obtain ⟨w, h0, h1, h2, h3⟩ := hP
  -- some strategy is legal
  obtain ⟨f0, hf0⟩ : ∃ f0 : Fin r → X → A, ∀ i x, f0 i x ∈ N x := by
    obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨f, h2 f hf⟩
  let e := Fintype.equivFin (Fin r → X → A)
  let g : Fin (Fintype.card (Fin r → X → A)) → Fin r → X → A := fun k =>
    if ∀ i x, e.symm k i x ∈ N x then e.symm k else f0
  have hg : ∀ k i x, g k i x ∈ N x := by
    intro k i x
    dsimp only [g]; split_ifs with h; exacts [h i x, hf0 i x]
  have hge : ∀ f, w f ≠ 0 → g (e f) = f := by
    intro f hf
    dsimp only [g]; rw [Equiv.symm_apply_apply, if_pos (h2 f hf)]
  let v : (Fin r → Fin (Fintype.card (Fin r → X → A))) → ℝ := fun p =>
    ∑ f, if p = fun _ => e f then w f else 0
  have hv : ∀ F : (Fin r → Fin (Fintype.card (Fin r → X → A))) → ℂ,
      ∑ p, (v p : ℂ) * F p = ∑ f, (w f : ℂ) * F fun _ => e f := by
    intro F
    simp only [v]
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_eq_single fun _ => e f]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  let Q : QuantumStrategy r N :=
    { dim := fun _ => Fintype.card (Fin r → X → A)
      ρ := Matrix.diagonal fun p => (v p : ℂ)
      M := fun i x a => Matrix.diagonal fun k => ((if g k i x = a then 1 else 0 : ℝ) : ℂ)
      state_pos := diagonal_posSemidef fun p => sum_nonneg fun f _ => by
        split_ifs; exacts [h0 f, le_rfl]
      state_trace := by
        rw [Matrix.trace_diagonal]
        have := hv fun _ => 1
        simp only [mul_one] at this
        rw [this]; exact_mod_cast h1
      meas_pos := fun i x a => diagonal_posSemidef fun k => by split_ifs <;> norm_num
      meas_sum := fun i x => by
        ext k l
        rw [Matrix.sum_apply]
        by_cases h : k = l
        · subst h
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [← Complex.ofReal_sum, sum_ite_eq univ (g k i x), if_pos (mem_univ _)]
          exact Complex.ofReal_one
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      meas_legal := fun i x a ha => by
        ext k l
        by_cases h : k = l
        · subst h
          have : g k i x ≠ a := fun h => ha (h ▸ hg k i x)
          simp [this]
        · simp [Matrix.diagonal_apply_ne _ h] }
  refine ⟨Q, fun x hx a => ?_⟩
  rw [h3 x hx a]
  have hb : Q.born x a = ∑ p, (v p : ℂ) *
      ∏ i, ((if g (p i) i (x i) = a i then 1 else 0 : ℝ) : ℂ) := by
    unfold QuantumStrategy.born Matrix.trace
    refine sum_congr rfl fun p _ => ?_
    change ((Matrix.diagonal fun p => (v p : ℂ)) * tensor fun i =>
      Matrix.diagonal fun k => ((if g k i (x i) = a i then 1 else 0 : ℝ) : ℂ)) p p = _
    rw [Matrix.diagonal_mul]
    congr 1
    unfold tensor
    exact prod_congr rfl fun i _ => Matrix.diagonal_apply_eq _ _
  rw [hb, hv]
  push_cast
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : w f = 0
  · simp [hf]
  · simp only [hge f hf]
    by_cases h : (fun i => f i (x i)) = a
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [if_neg h, prod_eq_zero (mem_univ i) (by rw [if_neg hi]; simp)]; simp

end Rendezvous
