import Rendezvous.Defs

/-!
# Classical behaviours and deterministic strategies

The score of a classical behaviour is an average of scores of deterministic strategies.
-/

open Finset
open scoped BigOperators

namespace Rendezvous

variable {r : ℕ} {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- The score of a deterministic strategy, a natural number. -/
def detScore (R : Rule) (f : Fin r → X → A) : ℕ :=
  ∑ x : Fin r → X with R.Allows x, ∑ a : A, if (fun i => f i (x i)) = fun _ => a then 1 else 0

/-- The behaviour of a deterministic strategy. -/
def det (f : Fin r → X → A) : Behaviour r X A := fun x a =>
  if (fun i => f i (x i)) = a then 1 else 0

theorem score_det (R : Rule) (f : Fin r → X → A) : score R (det f) = detScore R f := by
  unfold score detScore det
  push_cast
  rfl

theorem isClassical_det {N : X → Finset A} (R : Rule) {f : Fin r → X → A}
    (hf : ∀ i x, f i x ∈ N x) : IsClassical N R (det f) := by
  refine ⟨fun g => if g = f then 1 else 0, fun g => ?_, by simp, fun g hg => ?_, fun x _ a => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hg
    exact hg ▸ hf
  · unfold det
    rw [sum_eq_single f]
    · simp
    · intro g _ hg; simp [hg]
    · simp

/-- A bound for deterministic strategies holds for every classical behaviour. -/
theorem score_le_of_det {N : X → Finset A} {R : Rule} {B : ℕ}
    (hB : ∀ f : Fin r → X → A, (∀ i x, f i x ∈ N x) → detScore R f ≤ B)
    {P : Behaviour r X A} (hP : IsClassical N R P) : score R P ≤ B := by
  obtain ⟨w, h0, h1, h2, h3⟩ := hP
  have : score R P = ∑ f, w f * (detScore R f : ℝ) := by
    unfold score detScore
    push_cast
    simp only [mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [h3 x (mem_filter.1 hx).2]
    refine sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  rw [this]
  calc _ ≤ ∑ f, w f * (B : ℝ) := sum_le_sum fun f _ => by
        by_cases h : w f = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB f (h2 f h)) (h0 f)
    _ = B := by rw [← sum_mul, h1, one_mul]

/-- Every classical behaviour is no-signalling. -/
theorem IsClassical.isNoSignalling {N : X → Finset A} {R : Rule} {P : Behaviour r X A}
    (hP : IsClassical N R P) : IsNoSignalling N R P := by
  obtain ⟨w, h0, h1, h2, h3⟩ := hP
  constructor
  · intro x hx a
    rw [h3 x hx]
    exact sum_nonneg fun f _ => by split_ifs; exacts [h0 f, le_rfl]
  · intro x hx
    simp only [h3 x hx]
    rw [sum_comm]
    simpa using h1
  · intro x hx a ha i
    rw [h3 x hx] at ha
    obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero ha
    split_ifs at hf with h
    · rw [← h]; exact h2 f hf i (x i)
    · exact absurd rfl hf
  · intro S x y hx hy hxy b
    simp only [h3 x hx, h3 y hy]
    rw [sum_comm, sum_comm (s := univ.filter _)]
    refine sum_congr rfl fun f _ => ?_
    simp only [sum_ite_eq, mem_filter, mem_univ, true_and]
    exact if_congr (forall₂_congr fun i hi => by rw [hxy i hi]) rfl rfl

end Rendezvous
