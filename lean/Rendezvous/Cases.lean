import Rendezvous.Bipartite
import Rendezvous.Fano

/-!
# The moves of a deterministic third agent on `M7`

Agent 3 moves from `z` to destination number `g z` of `z`. There are `3 ^ 7` functions `g`.
For each of them the score is a sum of seven terms `both p x y a`, one for every `z`: the
other two agents start at the other two starts `x, y` of the destination `a`.

For most functions the bound follows from marginals alone. The certificate is a number
`s z ≤ 6` for every `z`. It means that `p x y a a` is estimated by `s z / 6` times the marginal
of agent 1 and `(6 - s z) / 6` times the marginal of agent 2. For the other functions the
certificate places the terms in the critical configuration of `Correlation.critical`.
-/

open Finset
open scoped BigOperators

namespace Rendezvous.Fano

/-- The other two starts of the destination `dest z k`. -/
def others : Fin 7 → Fin 3 → Fin 7 × Fin 7 :=
  ![![(1, 3), (2, 6), (4, 5)], ![(0, 3), (5, 6), (2, 4)],
    ![(0, 6), (3, 5), (1, 4)], ![(0, 1), (4, 6), (2, 5)],
    ![(0, 5), (3, 6), (1, 2)], ![(1, 6), (0, 4), (2, 3)],
    ![(0, 2), (1, 5), (3, 4)]]

variable (w : Fin 7 → ℕ)

/-- The term of `z` when agent 3 moves to destination number `k`. -/
def term (p : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (z : Fin 7) (k : Fin 3) : ℝ :=
  w (dest z k) * both p (others z k).1 (others z k).2 (dest z k)

/-! ### Certificates from marginals -/

/-- Six times the coefficient of the marginal `α x a`. -/
def load (g : Fin 7 → Fin 3) (s : Fin 7 → ℕ) (x a : Fin 7) : ℕ :=
  ∑ z, if dest z (g z) = a then
    w a * (if (others z (g z)).1 = x then s z else if (others z (g z)).2 = x then 6 - s z else 0)
  else 0

/-- The marginals prove the bound `B` for the function `g`. -/
def ByMarginals (g : Fin 7 → Fin 3) (s : Fin 7 → ℕ) (B : ℕ) : Prop :=
  (∀ z, s z ≤ 6) ∧ ∃ m : Fin 7 → ℕ, (∀ x a, load w g s x a ≤ m x) ∧ 2 * ∑ x, m x ≤ 6 * B

variable {w} {p : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ} {α β : Fin 7 → Fin 7 → ℝ}

theorem others_ne : ∀ z k, (others z k).1 ≠ (others z k).2 := by decide

theorem ByMarginals.bound (hp : Marginals p α β) {g : Fin 7 → Fin 3} {s : Fin 7 → ℕ} {B : ℕ}
    (h : ByMarginals w g s B) : ∑ z, term w p z (g z) ≤ B := by
  obtain ⟨hs, m, hm, hB⟩ := h
  have h1 : 6 * ∑ z, term w p z (g z) ≤
      ∑ x, ∑ a, (load w g s x a : ℝ) * (α x a + β x a) := by
    have e : ∑ x, ∑ a, (load w g s x a : ℝ) * (α x a + β x a) = ∑ z, (w (dest z (g z)) : ℝ) *
        (s z * (α (others z (g z)).1 (dest z (g z)) + β (others z (g z)).1 (dest z (g z))) +
          (6 - s z) * (α (others z (g z)).2 (dest z (g z)) +
            β (others z (g z)).2 (dest z (g z)))) := by
      have e1 : ∀ x a, (load w g s x a : ℝ) * (α x a + β x a) = ∑ z, if dest z (g z) = a then
          (w a * (if (others z (g z)).1 = x then (s z : ℝ) else
            if (others z (g z)).2 = x then (6 - s z : ℝ) else 0)) * (α x a + β x a) else 0 := by
        intro x a
        unfold load
        push_cast
        rw [sum_mul]
        refine sum_congr rfl fun z _ => ?_
        rw [Nat.cast_sub (hs z)]
        split_ifs <;> simp
      simp only [e1]
      simp_rw [sum_comm (s := (univ : Finset (Fin 7))) (t := (univ : Finset (Fin 7)))
        (f := fun a z => if dest z (g z) = a then _ else _)]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      simp only [sum_ite_eq, mem_univ, if_true]
      have hne := others_ne z (g z)
      have e2 : ∀ x, (w (dest z (g z)) : ℝ) * (if (others z (g z)).1 = x then (s z : ℝ) else
            if (others z (g z)).2 = x then (6 - s z : ℝ) else 0) *
            (α x (dest z (g z)) + β x (dest z (g z))) =
          (if (others z (g z)).1 = x then (w (dest z (g z)) : ℝ) * s z *
            (α x (dest z (g z)) + β x (dest z (g z))) else 0) +
          if (others z (g z)).2 = x then (w (dest z (g z)) : ℝ) * (6 - s z) *
            (α x (dest z (g z)) + β x (dest z (g z))) else 0 := by
        intro x
        by_cases h1 : (others z (g z)).1 = x
        · rw [if_pos h1, if_pos h1, if_neg fun h2 => hne (h1.trans h2.symm), add_zero]
        · rw [if_neg h1, if_neg h1, zero_add]
          split_ifs <;> simp
      rw [sum_congr rfl fun x _ => e2 x, sum_add_distrib]
      simp only [sum_ite_eq, mem_univ, if_true]
      ring
    rw [e, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have h6 : (s z : ℝ) ≤ 6 := by exact_mod_cast hs z
    have h0 : (0 : ℝ) ≤ s z := Nat.cast_nonneg _
    have hw : (0 : ℝ) ≤ w (dest z (g z)) := Nat.cast_nonneg _
    unfold term both
    set x := (others z (g z)).1
    set y := (others z (g z)).2
    set a := dest z (g z)
    have k1 := mul_le_mul_of_nonneg_left (hp.le_left x y a a) h0
    have k2 := mul_le_mul_of_nonneg_left (hp.le_right x y a a) (sub_nonneg.2 h6)
    have k3 := mul_le_mul_of_nonneg_left (hp.le_left y x a a) (sub_nonneg.2 h6)
    have k4 := mul_le_mul_of_nonneg_left (hp.le_right y x a a) h0
    have : 6 * (p x y a a + p y x a a) ≤
        s z * (α x a + β x a) + (6 - s z) * (α y a + β y a) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  have h2 : ∑ x, ∑ a, (load w g s x a : ℝ) * (α x a + β x a) ≤
      ∑ x, 2 * (m x : ℝ) := by
    refine sum_le_sum fun x _ => ?_
    have : ∑ a, (load w g s x a : ℝ) * (α x a + β x a) ≤
        ∑ a, (m x : ℝ) * (α x a + β x a) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_
        (add_nonneg (hp.left_nonneg x a) (hp.right_nonneg x a))
      exact_mod_cast hm x a
    refine this.trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, hp.total₁, hp.total₂]; ring
  have h3 : ∑ x, 2 * (m x : ℝ) ≤ 6 * B := by
    rw [← mul_sum]; exact_mod_cast hB
  linarith

/-! ### Certificates from the critical configuration -/

/-- The five starts and four destinations of a critical configuration, and two more pairs that
share the start `x`. -/
structure Config where
  (h k l m₁ m₂ a b₁ b₂ c x y₁ e₁ y₂ e₂ : Fin 7)
  deriving DecidableEq

/-- The pairs of a configuration with their destinations, in the order used in
`Correlation.critical`. -/
def Config.edge (C : Config) : Fin 8 → Fin 7 × Fin 7 × Fin 7 :=
  ![(C.l, C.h, C.a), (C.h, C.k, C.a), (C.k, C.m₁, C.b₁), (C.k, C.m₂, C.b₂), (C.h, C.m₁, C.c),
    (C.h, C.m₂, C.c), (C.x, C.y₁, C.e₁), (C.x, C.y₂, C.e₂)]

/-- The first two pairs have weight 1 and the others have weight `t`. -/
def weight (t : ℕ) : Fin 8 → ℕ := ![1, 1, t, t, t, t, t, t]

/-- Every term with a positive weight is a term of the configuration `C`, and different `z`
give different terms. -/
def ByConfig (w : Fin 7 → ℕ) (t : ℕ) (g : Fin 7 → Fin 3) (C : Config) (f : Fin 7 → Fin 8) :
    Prop :=
  (C.a ≠ C.b₁ ∧ C.a ≠ C.b₂ ∧ C.b₁ ≠ C.b₂ ∧ C.a ≠ C.c ∧ C.b₁ ≠ C.c ∧ C.b₂ ≠ C.c ∧ C.e₁ ≠ C.e₂) ∧
  (∀ z z', f z = f z' → z = z') ∧
  ∀ z, w (dest z (g z)) = 0 ∨ w (dest z (g z)) = weight t (f z) ∧
    dest z (g z) = (C.edge (f z)).2.2 ∧
    ((others z (g z)).1 = (C.edge (f z)).1 ∧ (others z (g z)).2 = (C.edge (f z)).2.1 ∨
      (others z (g z)).2 = (C.edge (f z)).1 ∧ (others z (g z)).1 = (C.edge (f z)).2.1)

theorem ByConfig.le (hp : Marginals p α β) {t : ℕ} {g : Fin 7 → Fin 3} {C : Config}
    {f : Fin 7 → Fin 8} (h : ByConfig w t g C f) : ∑ z, term w p z (g z) ≤
      ∑ i, (weight t i : ℝ) * both p (C.edge i).1 (C.edge i).2.1 (C.edge i).2.2 := by
  obtain ⟨-, hf, hz⟩ := h
  have h0 : ∀ i, 0 ≤ (weight t i : ℝ) * both p (C.edge i).1 (C.edge i).2.1 (C.edge i).2.2 :=
    fun i => mul_nonneg (Nat.cast_nonneg _) (hp.both_nonneg _ _ _)
  calc _ ≤ ∑ z, (weight t (f z) : ℝ) *
        both p (C.edge (f z)).1 (C.edge (f z)).2.1 (C.edge (f z)).2.2 := by
        refine sum_le_sum fun z _ => ?_
        rcases hz z with h1 | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
        · unfold term; rw [h1, Nat.cast_zero, zero_mul]; exact h0 _
        · unfold term; rw [h1, ← h2, ← h3, ← h4]
        · unfold term; rw [h1, ← h2, ← h3, ← h4, hp.both_comm]
    _ = ∑ i ∈ univ.image f, (weight t i : ℝ) *
        both p (C.edge i).1 (C.edge i).2.1 (C.edge i).2.2 :=
        (sum_image (f := fun i => (weight t i : ℝ) *
          both p (C.edge i).1 (C.edge i).2.1 (C.edge i).2.2) fun a _ b _ hab => hf a b hab).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h0 i

theorem ByConfig.uniform (hc : Correlation p) {g : Fin 7 → Fin 3} {C : Config}
    {f : Fin 7 → Fin 8} (h : ByConfig w 1 g C f) :
    ∑ z, term w p z (g z) ≤ (38 + 8 * √2) / 7 := by
  obtain ⟨α, β, hp, -⟩ := hc.exists_moments
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.1
  have k1 := (hc.critical C.h C.k C.l C.m₁ C.m₂ h1 h2 h3 h4 h5 h6).1
  have k2 := hp.star_le_two C.x C.y₁ C.y₂ h7
  refine (h.le hp).trans ?_
  rw [Fin.sum_univ_eight]
  simp only [weight, Config.edge]
  simp
  linarith

theorem ByConfig.biased (hc : Correlation p) {g : Fin 7 → Fin 3} {C : Config}
    {f : Fin 7 → Fin 8} (h : ByConfig w 2 g C f) : ∑ z, term w p z (g z) ≤ 88 / 7 := by
  obtain ⟨α, β, hp, -⟩ := hc.exists_moments
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.1
  have k1 := (hc.critical C.h C.k C.l C.m₁ C.m₂ h1 h2 h3 h4 h5 h6).2
  have k2 := hp.star_le_two C.x C.y₁ C.y₂ h7
  refine (h.le hp).trans ?_
  rw [Fin.sum_univ_eight]
  simp only [weight, Config.edge]
  simp
  linarith

end Rendezvous.Fano
