import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite probability distributions and gluing

`glue` combines two distributions on functions `X → A` that agree on a set `S` of
coordinates. This is the only step in which local distributions become global ones.
-/

open Finset
open scoped BigOperators Classical

namespace Rendezvous

/-- A probability distribution on a finite type. -/
structure Dist (Ω : Type*) [Fintype Ω] where
  /-- The weights. -/
  w : Ω → ℝ
  nonneg : ∀ o, 0 ≤ w o
  total : ∑ o, w o = 1

namespace Dist
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- The probability of an event. -/
noncomputable def pr (μ : Dist Ω) (p : Ω → Prop) : ℝ := ∑ o, if p o then μ.w o else 0

theorem pr_nonneg (μ : Dist Ω) (p : Ω → Prop) : 0 ≤ μ.pr p :=
  sum_nonneg fun o _ => by split_ifs; exacts [μ.nonneg o, le_rfl]

theorem pr_mono (μ : Dist Ω) {p q : Ω → Prop} (h : ∀ o, μ.w o ≠ 0 → p o → q o) :
    μ.pr p ≤ μ.pr q := by
  refine sum_le_sum fun o _ => ?_
  by_cases h0 : μ.w o = 0
  · simp [h0]
  · by_cases hp : p o
    · simp [hp, h o h0 hp]
    · simp only [hp, if_false]; split_ifs; exacts [μ.nonneg o, le_rfl]

theorem pr_congr (μ : Dist Ω) {p q : Ω → Prop} (h : ∀ o, μ.w o ≠ 0 → (p o ↔ q o)) :
    μ.pr p = μ.pr q :=
  le_antisymm (μ.pr_mono fun o h0 => (h o h0).1) (μ.pr_mono fun o h0 => (h o h0).2)

theorem pr_true (μ : Dist Ω) : μ.pr (fun _ => True) = 1 := by simp [pr, μ.total]

theorem pr_le_one (μ : Dist Ω) (p : Ω → Prop) : μ.pr p ≤ 1 :=
  μ.pr_true ▸ μ.pr_mono fun _ _ _ => trivial

theorem pr_eq_zero (μ : Dist Ω) {p : Ω → Prop} (h : ∀ o, μ.w o ≠ 0 → ¬ p o) : μ.pr p = 0 := by
  rw [μ.pr_congr (q := fun _ => False) fun o h0 => iff_of_false (h o h0) id]; simp [pr]

theorem pr_eq_one (μ : Dist Ω) {p : Ω → Prop} (h : ∀ o, μ.w o ≠ 0 → p o) : μ.pr p = 1 := by
  rw [μ.pr_congr (q := fun _ => True) fun o h0 => iff_of_true (h o h0) trivial, pr_true]

theorem w_le_pr (μ : Dist Ω) {p : Ω → Prop} {o : Ω} (h : p o) : μ.w o ≤ μ.pr p := by
  have := single_le_sum (f := fun o => if p o then μ.w o else 0)
    (fun o _ => by dsimp only; split_ifs; exacts [μ.nonneg o, le_rfl]) (mem_univ o)
  simpa [h] using this

theorem pr_eq (μ : Dist Ω) (o : Ω) : μ.pr (fun o' => o' = o) = μ.w o := by simp [pr]

theorem w_ne_zero_of_pr {μ : Dist Ω} {p : Ω → Prop} (h : μ.pr p ≠ 0) :
    ∃ o, μ.w o ≠ 0 ∧ p o := by
  by_contra hc; push_neg at hc; exact h (μ.pr_eq_zero hc)

/-- The distribution concentrated at one point. -/
noncomputable def pure (o : Ω) : Dist Ω where
  w o' := if o' = o then 1 else 0
  nonneg _ := by split_ifs <;> norm_num
  total := by simp

theorem pr_pure (o : Ω) (p : Ω → Prop) : (pure o).pr p = if p o then 1 else 0 := by
  unfold pr pure
  rw [sum_eq_single o] <;> simp +contextual

/-- Draw `o` from `μ`, then draw from `κ o`. -/
noncomputable def bind (μ : Dist Ω) (κ : Ω → Dist Ω') : Dist Ω' where
  w o' := ∑ o, μ.w o * (κ o).w o'
  nonneg o' := sum_nonneg fun o _ => mul_nonneg (μ.nonneg o) ((κ o).nonneg o')
  total := by
    rw [sum_comm]
    simp only [← mul_sum, (κ _).total, mul_one, μ.total]

theorem pr_bind (μ : Dist Ω) (κ : Ω → Dist Ω') (p : Ω' → Prop) :
    (μ.bind κ).pr p = ∑ o, μ.w o * (κ o).pr p := by
  unfold pr bind
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o' _ => ?_
  split_ifs <;> simp

/-- The image of a distribution under a function. -/
noncomputable def map (φ : Ω → Ω') (μ : Dist Ω) : Dist Ω' := μ.bind fun o => pure (φ o)

theorem pr_map (φ : Ω → Ω') (μ : Dist Ω) (p : Ω' → Prop) :
    (μ.map φ).pr p = μ.pr fun o => p (φ o) := by
  rw [map, pr_bind]
  refine sum_congr rfl fun o _ => ?_
  rw [pr_pure]; split_ifs <;> simp

/-- `μ` conditioned on an event of positive probability. -/
noncomputable def cond (μ : Dist Ω) (p : Ω → Prop) (h : μ.pr p ≠ 0) : Dist Ω where
  w o := (if p o then μ.w o else 0) / μ.pr p
  nonneg o := div_nonneg (by split_ifs; exacts [μ.nonneg o, le_rfl]) (μ.pr_nonneg p)
  total := by rw [← sum_div]; exact div_self h

theorem cond_supp {μ : Dist Ω} {p : Ω → Prop} {h : μ.pr p ≠ 0} {o : Ω}
    (ho : (μ.cond p h).w o ≠ 0) : p o ∧ μ.w o ≠ 0 := by
  unfold cond at ho
  by_cases hp : p o
  · refine ⟨hp, fun h0 => ho ?_⟩; simp [h0]
  · simp [hp] at ho

theorem pr_cond (μ : Dist Ω) (p q : Ω → Prop) (h : μ.pr p ≠ 0) :
    (μ.cond p h).pr q = μ.pr (fun o => p o ∧ q o) / μ.pr p := by
  unfold pr cond
  rw [sum_div]
  refine sum_congr rfl fun o _ => ?_
  by_cases hp : p o <;> by_cases hq : q o <;> simp [hp, hq, pr]

end Dist

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A]

/-- `f` and `k` agree on `S`. -/
def Agree (S : Finset X) (k f : X → A) : Prop := ∀ x ∈ S, f x = k x

/-- `μ` and `ν` have the same marginal distribution on the coordinates in `S`. -/
def SameOn (S : Finset X) (μ ν : Dist (X → A)) : Prop :=
  ∀ k, μ.pr (Agree S k) = ν.pr (Agree S k)

theorem SameOn.symm {S : Finset X} {μ ν : Dist (X → A)} (h : SameOn S μ ν) : SameOn S ν μ :=
  fun k => (h k).symm

theorem SameOn.trans {S : Finset X} {μ ν ξ : Dist (X → A)} (h : SameOn S μ ν)
    (h' : SameOn S ν ξ) : SameOn S μ ξ := fun k => (h k).trans (h' k)

/-- An event that depends only on the coordinates in `S` has the same probability. -/
theorem SameOn.pr_eq {S : Finset X} {μ ν : Dist (X → A)} (h : SameOn S μ ν)
    {p : (X → A) → Prop} (hp : ∀ f g, Agree S f g → (p f ↔ p g)) : μ.pr p = ν.pr p := by
  rcases isEmpty_or_nonempty (X → A) with he | ⟨⟨k0⟩⟩
  · simp [Dist.pr]
  let ret : (X → A) → (X → A) := fun f x => if x ∈ S then f x else k0 x
  have key : ∀ ξ : Dist (X → A), ξ.pr p =
      ∑ k ∈ univ.image ret, if p k then ξ.pr (Agree S k) else 0 := by
    intro ξ
    unfold Dist.pr
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image ret) (g := ret)
      fun f _ => mem_image_of_mem _ (mem_univ f)]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨f0, -, rfl⟩ := mem_image.1 hk
    have hret : ∀ f, ret f = ret f0 ↔ Agree S (ret f0) f := by
      intro f
      constructor
      · intro he x hx
        have := congrFun he x
        simpa [ret, hx] using this
      · intro he; funext x
        by_cases hx : x ∈ S
        · have := he x hx; simpa [ret, hx] using this
        · simp [ret, hx]
    rw [sum_filter]
    split_ifs with hpk
    · refine sum_congr rfl fun f _ => ?_
      by_cases hf : ret f = ret f0
      · have := (hret f).1 hf
        simp [hf, this, (hp _ _ this).1 hpk]
      · rw [if_neg hf, if_neg fun h => hf ((hret f).2 h)]
    · refine sum_eq_zero fun f _ => ?_
      by_cases hf : ret f = ret f0
      · have := (hret f).1 hf
        simp [show ¬ p f from fun h => hpk ((hp _ _ this).2 h)]
      · simp [hf]
  rw [key, key]
  exact sum_congr rfl fun k _ => by rw [h k]

theorem SameOn.mono {S T : Finset X} {μ ν : Dist (X → A)} (h : SameOn S μ ν) (hT : T ⊆ S) :
    SameOn T μ ν := fun k => h.pr_eq fun f g hfg => by
  constructor <;> intro H x hx
  · rw [hfg x (hT hx), H x hx]
  · rw [← hfg x (hT hx), H x hx]

/-- **Gluing.** Let `μ` and `ν` agree on `S ⊆ D`. Then some distribution has the marginal
of `ν` on `D`, and the marginal of `μ` on every set that meets `D` only inside `S`. -/
theorem glue (μ ν : Dist (X → A)) {S D : Finset X} (hSD : S ⊆ D) (h : SameOn S μ ν) :
    ∃ ξ : Dist (X → A), SameOn D ξ ν ∧ ∀ C : Finset X, C ∩ D ⊆ S → SameOn C ξ μ := by
  let merge : (X → A) → (X → A) → (X → A) := fun f g x => if x ∈ D then g x else f x
  let κ : (X → A) → Dist (X → A) := fun f =>
    if hf : ν.pr (Agree S f) ≠ 0 then (ν.cond _ hf).map (merge f) else Dist.pure f
  have hpos : ∀ f, μ.w f ≠ 0 → ν.pr (Agree S f) ≠ 0 := by
    intro f hf h0
    have h1 := μ.w_le_pr (p := Agree S f) (o := f) fun _ _ => rfl
    rw [h f, h0] at h1
    exact hf (le_antisymm h1 (μ.nonneg f))
  refine ⟨μ.bind κ, fun k => ?_, fun C hC k => ?_⟩
  · -- the marginal on `D`
    have hκ : ∀ f, μ.w f * (κ f).pr (Agree D k) =
        (if Agree S k f then μ.w f else 0) * (ν.pr (Agree D k) / ν.pr (Agree S k)) := by
      intro f
      by_cases hf : μ.w f = 0
      · simp [hf]
      have hf' := hpos f hf
      simp only [κ, hf', ne_eq, not_false_eq_true, dite_true, Dist.pr_map, Dist.pr_cond]
      by_cases hk : Agree S k f
      · have e1 : Agree S f = Agree S k := by
          funext g; apply propext
          constructor <;> intro H x hx
          · rw [H x hx, hk x hx]
          · rw [H x hx, hk x hx]
        rw [if_pos hk, e1]
        congr 2
        refine ν.pr_congr fun g _ => ⟨fun H x hx => ?_, fun H => ⟨fun x hx => H x (hSD hx), fun x hx => ?_⟩⟩
        · have := H.2 x hx; simpa [merge, hx] using this
        · simpa [merge, hx] using H x hx
      · rw [if_neg hk, zero_mul]
        rw [ν.pr_eq_zero, zero_div, mul_zero]
        rintro g - ⟨H1, H2⟩
        refine hk fun x hx => ?_
        have := H2 x (hSD hx)
        rw [← H1 x hx]; simpa [merge, hSD hx] using this
    rw [Dist.pr_bind, sum_congr rfl fun f _ => hκ f, ← sum_mul]
    change μ.pr (Agree S k) * _ = _
    rw [h k]
    by_cases h0 : ν.pr (Agree S k) = 0
    · have : ν.pr (Agree D k) ≤ ν.pr (Agree S k) := ν.pr_mono fun g _ H x hx => H x (hSD hx)
      rw [h0, zero_mul]; exact le_antisymm (ν.pr_nonneg _) (h0 ▸ this)
    · exact mul_div_cancel₀ _ h0
  · -- the marginal on `C`
    rw [Dist.pr_bind]
    refine sum_congr rfl fun f _ => ?_
    by_cases hf : μ.w f = 0
    · simp [hf]
    have hf' := hpos f hf
    simp only [κ, hf', ne_eq, not_false_eq_true, dite_true, Dist.pr_map]
    have key : ∀ g, ((ν.cond _ hf').w g ≠ 0) → (Agree C k (merge f g) ↔ Agree C k f) := by
      intro g hg
      have hg := (Dist.cond_supp hg).1
      have : ∀ x ∈ C, merge f g x = f x := by
        intro x hx
        by_cases hD : x ∈ D
        · simp only [merge, hD, if_true]; exact hg x (hC (mem_inter.2 ⟨hx, hD⟩))
        · simp [merge, hD]
      constructor <;> intro H x hx
      · rw [← this x hx, H x hx]
      · rw [this x hx, H x hx]
    split_ifs with hk
    · rw [Dist.pr_eq_one _ fun g hg => (key g hg).2 hk, mul_one]
    · rw [Dist.pr_eq_zero _ fun g hg H => hk ((key g hg).1 H), mul_zero]

end Rendezvous
