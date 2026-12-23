import Rendezvous.SosData

/-!
# The central inequality

Let `E, F, G, X, Y` be the projections 1 to 5 of agent 1 and `E', F', G', X', Y'` those of
agent 2, with `F G = 0`. `core φ t` is the expectation of

  `E + E' + (1 - F - G) E' + E (1 - F' - G')`
  `+ t (X F' + F X' + (1 - X) (1 - E') + (1 - E) (1 - X'))`
  `+ t (Y G' + G Y' + (1 - Y) (1 - E') + (1 - E) (1 - Y'))`.

It is at most `(24 + 8 √2) / 7` for `t = 1` and at most `60 / 7` for `t = 2`. Both bounds are
attained by the strategies of the paper.
-/

set_option maxRecDepth 100000

namespace Rendezvous.Sos

/-- The expectation of the operator in the header of this file. -/
def core (φ : ℕ → ℕ → ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  2 * φ 1 0 0 0 + 2 * φ 0 0 1 0 - φ 1 0 2 0 - φ 1 0 3 0 - φ 2 0 1 0 - φ 3 0 1 0 +
    t * (4 * φ 0 0 0 0 - 2 * φ 1 0 0 0 - 2 * φ 0 0 1 0
      - φ 4 0 0 0 - φ 0 0 4 0 - φ 5 0 0 0 - φ 0 0 5 0
      + φ 1 0 4 0 + φ 4 0 1 0 + φ 1 0 5 0 + φ 5 0 1 0
      + φ 4 0 2 0 + φ 2 0 4 0 + φ 5 0 3 0 + φ 3 0 5 0)

/-- `v D - D core`, where `c = v D`. -/
def target (t D : ℤ) (c : ℤ × ℤ) : List (ℕ × ℤ × ℤ) :=
  [(enc 0 0 0 0, c.1 - 4 * t * D, c.2),
    (enc 1 0 0 0, (2 * t - 2) * D, 0), (enc 0 0 1 0, (2 * t - 2) * D, 0),
    (enc 1 0 2 0, D, 0), (enc 1 0 3 0, D, 0), (enc 2 0 1 0, D, 0), (enc 3 0 1 0, D, 0),
    (enc 4 0 0 0, t * D, 0), (enc 0 0 4 0, t * D, 0), (enc 5 0 0 0, t * D, 0),
    (enc 0 0 5 0, t * D, 0),
    (enc 1 0 4 0, -t * D, 0), (enc 4 0 1 0, -t * D, 0), (enc 1 0 5 0, -t * D, 0),
    (enc 5 0 1 0, -t * D, 0), (enc 4 0 2 0, -t * D, 0), (enc 2 0 4 0, -t * D, 0),
    (enc 5 0 3 0, -t * D, 0), (enc 3 0 5 0, -t * D, 0)]

theorem eval_target (φ : ℕ → ℕ → ℕ → ℕ → ℝ) (t D : ℤ) (c : ℤ × ℤ) :
    eval φ (target t D c) = val c * φ 0 0 0 0 - D * core φ t := by
  simp only [eval, target, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [dec_enc (φ := φ) (show (0 : ℕ) < 6 by norm_num) (show (0 : ℕ) < 6 by norm_num),
    dec_enc (φ := φ) (show (1 : ℕ) < 6 by norm_num) (show (0 : ℕ) < 6 by norm_num),
    dec_enc (φ := φ) (show (2 : ℕ) < 6 by norm_num) (show (0 : ℕ) < 6 by norm_num),
    dec_enc (φ := φ) (show (3 : ℕ) < 6 by norm_num) (show (0 : ℕ) < 6 by norm_num),
    dec_enc (φ := φ) (show (4 : ℕ) < 6 by norm_num) (show (0 : ℕ) < 6 by norm_num),
    dec_enc (φ := φ) (show (5 : ℕ) < 6 by norm_num) (show (0 : ℕ) < 6 by norm_num),
    show (0 : ℕ) < 6 by norm_num, show (1 : ℕ) < 6 by norm_num, show (2 : ℕ) < 6 by norm_num,
    show (3 : ℕ) < 6 by norm_num, show (4 : ℕ) < 6 by norm_num, show (5 : ℕ) < 6 by norm_num]
  unfold val core
  push_cast
  ring

theorem uniform_check :
    check W uniformS (target 1 uniformD (24 * (uniformD / 7), 8 * (uniformD / 7))) = true := by
  decide +kernel

theorem biased_check : check W biasedS (target 2 biasedD (60 * (biasedD / 7), 0)) = true := by
  decide +kernel

variable {φ : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- The inequality for uniformly random starts. -/
theorem core_uniform (h : Moments φ) : core φ 1 ≤ (24 + 8 * √2) / 7 * φ 0 0 0 0 := by
  have h1 := nonneg_of_check h uniform_check
  rw [eval_target] at h1
  obtain ⟨k, hk⟩ : (7 : ℤ) ∣ uniformD := by decide +kernel
  have hp : (0 : ℤ) < uniformD := by decide +kernel
  have hk0 : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have e : uniformD / 7 = k := by omega
  rw [e, hk] at h1
  unfold val at h1
  push_cast at h1
  have : 0 ≤ k * ((24 + 8 * √2) * φ 0 0 0 0 - 7 * core φ 1) := by linarith
  have := nonneg_of_mul_nonneg_right this hk0
  linarith

/-- The inequality for the biased starts. -/
theorem core_biased (h : Moments φ) : core φ 2 ≤ 60 / 7 * φ 0 0 0 0 := by
  have h1 := nonneg_of_check h biased_check
  rw [eval_target] at h1
  obtain ⟨k, hk⟩ : (7 : ℤ) ∣ biasedD := by decide +kernel
  have hp : (0 : ℤ) < biasedD := by decide +kernel
  have hk0 : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have e : biasedD / 7 = k := by omega
  rw [e, hk] at h1
  unfold val at h1
  push_cast at h1
  have : 0 ≤ k * (60 * φ 0 0 0 0 - 7 * core φ 2) := by linarith
  have := nonneg_of_mul_nonneg_right this hk0
  linarith

end Rendezvous.Sos
