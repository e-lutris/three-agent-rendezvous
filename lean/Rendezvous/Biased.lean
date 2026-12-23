import Rendezvous.Limit
import Rendezvous.Theorem1

/-!
# The biased starts

A vertex `a` is chosen with probability 1/9 for `a = 4` and 2/9 for each of 0, 1, 2 and 5. The
agents start at the three neighbours of `a`, in random order. They win when they all reach `a`,
since two different vertices never have the same three neighbours.
-/

open Finset
open scoped BigOperators

namespace Rendezvous

/-- The distribution of the starting triple. A triple of three different neighbours of `a` has
probability `bias a / 54`. -/
noncomputable def biasedStarts (x : Fin 3 → Fin 7) : ℝ :=
  if Function.Injective x then
    ((∑ a, if ∀ i, a ∈ M7.N (x i) then Fano.bias a else 0 : ℕ) : ℝ) / 54
  else 0

namespace Fano

theorem biasedStarts_nonneg (x : Fin 3 → Fin 7) : 0 ≤ biasedStarts x := by
  unfold biasedStarts; split_ifs <;> positivity

theorem count_biasedStarts : (∑ x : Fin 3 → Fin 7 with Function.Injective x,
    ∑ a, if ∀ i, a ∈ M7.N (x i) then bias a else 0) = 54 := by decide +kernel

theorem sum_biasedStarts : ∑ x, biasedStarts x = 1 := by
  unfold biasedStarts
  rw [← sum_filter, ← sum_div, ← Nat.cast_sum, count_biasedStarts]
  norm_num

theorem common_unique : ∀ x : Fin 3 → Fin 7, Function.Injective x → ∀ a b,
    (∀ i, a ∈ M7.N (x i)) → (∀ i, b ∈ M7.N (x i)) → a = b := by decide +kernel

/-- The winning probability in terms of the weighted score. -/
theorem winProbOf_biasedStarts {P : Behaviour 3 (Fin 7) (Fin 7)}
    (hP : ∀ x, Rule.distinct.Allows x → ∀ a, P x a ≠ 0 → ∀ i, a i ∈ M7.N (x i)) :
    winProbOf biasedStarts P = weightedScore bias P / 54 := by
  unfold winProbOf weightedScore biasedStarts
  rw [sum_div, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [mul_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    by_cases h0 : P x (fun _ => a) = 0
    · rw [h0]; simp
    · have ha := hP x hx _ h0
      have e : (∑ b, if ∀ i, b ∈ M7.N (x i) then bias b else 0) = bias a := by
        rw [sum_eq_single a, if_pos ha]
        · intro b _ hb; exact if_neg fun h => hb (common_unique x hx b a h ha)
        · intro h; exact absurd (mem_univ a) h
      rw [e]; ring
  · simp

/-! ### Quantum -/

/-- The weighted score of the family of Theorem 1. -/
theorem biasedScore_family (p r c s : ℝ) (hp : 2 * p ^ 2 + r ^ 2 = 1) (hc : c ^ 2 + s ^ 2 = 1) :
    weightedScore bias (data p r c s hp hc).behaviour =
      4 + 12 * p ^ 2 + 8 * r ^ 2 * c ^ 2 + 4 * (p * c + r * s) ^ 2 := by
  rw [weightedScore_eq (p := (data p r c s hp hc).pair)
    (m := fun z a => if a = third z then 1 else 0)]
  · simp only [Fin.sum_univ_seven, Fin.sum_univ_three, term, both, PairData.pair]
    simp [others, dest, third, bias, data, meas, V, E0, E1, Wp, Wm, I3]
    linear_combination 4 * hp - 8 * r ^ 2 * hc
  · intro z a ha
    exact if_neg fun h : a = third z => ha (h ▸ (data p r c s hp hc).third z)
  · rintro x y a b (h | h)
    · exact PairData.pair_eq_zero_left _ h
    · exact PairData.pair_eq_zero_right _ h
  · intro x a
    unfold PairData.behaviour
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [mul_zero]

/-- The parameters of the best strategy for the biased starts. -/
theorem biased_optimal : 2 * (√2 / √7) ^ 2 + (√3 / √7) ^ 2 = 1 ∧
    (√2 * √3 / √7) ^ 2 + (1 / √7) ^ 2 = 1 ∧
    4 + 12 * (√2 / √7) ^ 2 + 8 * (√3 / √7) ^ 2 * (√2 * √3 / √7) ^ 2 +
      4 * (√2 / √7 * (√2 * √3 / √7) + √3 / √7 * (1 / √7)) ^ 2 = 88 / 7 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : (√7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h0 : √7 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, div_pow, h2, h3, h7]; norm_num
  · rw [div_pow, div_pow, mul_pow, h2, h3, h7]; norm_num
  · have e : √2 / √7 * (√2 * √3 / √7) + √3 / √7 * (1 / √7) = 3 * √3 / 7 := by
      rw [div_mul_div_comm, div_mul_div_comm, ← sq, h7, ← mul_assoc, ← sq, h2]; ring
    rw [e]
    simp only [div_pow, mul_pow, h2, h3, h7]; norm_num

theorem exists_biased_optimal : ∃ p r c s : ℝ, 2 * p ^ 2 + r ^ 2 = 1 ∧ c ^ 2 + s ^ 2 = 1 ∧
    4 + 12 * p ^ 2 + 8 * r ^ 2 * c ^ 2 + 4 * (p * c + r * s) ^ 2 = 88 / 7 :=
  ⟨_, _, _, _, biased_optimal⟩

/-! ### Classical -/

/-- The weighted score of a deterministic strategy, as a natural number. -/
def biasedCount (f : Fin 3 → Fin 7 → Fin 7) : ℕ :=
  ∑ x : Fin 3 → Fin 7 with Function.Injective x,
    ∑ a, bias a * if (fun i => f i (x i)) = fun _ => a then 1 else 0

theorem weightedScore_det (f : Fin 3 → Fin 7 → Fin 7) :
    weightedScore bias (det f) = biasedCount f := by
  unfold weightedScore biasedCount det
  push_cast; rfl

/-- A deterministic strategy with weighted score 12. -/
def biasedBest : Fin 3 → Fin 7 → Fin 7 :=
  ![![0, 0, 5, 0, 3, 5, 1], ![0, 0, 5, 0, 3, 5, 1], ![0, 0, 1, 5, 4, 2, 4]]

theorem biasedBest_legal : ∀ i x, biasedBest i x ∈ M7.N x := by decide

theorem biasedBest_count : biasedCount biasedBest = 12 := by decide +kernel

/-- No classical behaviour has a weighted score above 12. A deterministic strategy has an
integer score, and it is at most `88 / 7 < 13` because its agents are classical. -/
theorem biasedScore_le_of_classical {P : Behaviour 3 (Fin 7) (Fin 7)}
    (hP : IsClassical M7.N .distinct P) : weightedScore bias P ≤ 12 := by
  obtain ⟨w, h0, h1, h2, h3⟩ := hP
  have hf : ∀ f, w f ≠ 0 → weightedScore bias (det f) ≤ 12 := by
    intro f hf
    have h := biasedScore_le_of_oneClassical
      ((isClassical_det .distinct (h2 f hf)).isOneClassical (by norm_num))
    rw [weightedScore_det] at h ⊢
    have : (biasedCount f : ℝ) < (13 : ℕ) := by push_cast; linarith
    have : biasedCount f < 13 := by exact_mod_cast this
    exact_mod_cast Nat.lt_succ_iff.1 this
  have e : weightedScore bias P = ∑ f, w f * weightedScore bias (det f) := by
    have e1 : ∀ x ∈ univ.filter fun x : Fin 3 → Fin 7 => Function.Injective x, ∀ a,
        (bias a : ℝ) * P x (fun _ => a) = ∑ f, w f * (bias a * det f x fun _ => a) := by
      intro x hx a
      rw [h3 x (mem_filter.1 hx).2, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      unfold det; split_ifs <;> ring
    unfold weightedScore
    rw [sum_congr rfl fun x hx => sum_congr rfl fun a _ => e1 x hx a]
    simp only [mul_sum]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  rw [e]
  calc _ ≤ ∑ f, w f * 12 := sum_le_sum fun f _ => by
        by_cases h : w f = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hf f h) (h0 f)
    _ = 12 := by rw [← sum_mul, h1, one_mul]

end Fano

end Rendezvous
