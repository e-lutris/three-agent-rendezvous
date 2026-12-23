import Rendezvous.Core
import Rendezvous.Dilation
import Rendezvous.Quantum

/-!
# Two agents with projective measurements

`Correlation p` says that `p x y a b` is the probability of the outcomes `a, b` when agent 1
performs the projective measurement `x` and agent 2 the projective measurement `y` on a shared
state. The main results are bounds on sums of the numbers `both p x y a`.
-/

open Finset Matrix
open scoped BigOperators ComplexOrder Kronecker

set_option linter.unusedSectionVars false

namespace Rendezvous

variable {X A : Type*} [Fintype A] [DecidableEq A]

/-- The outcome probabilities of projective measurements on a shared state. -/
def Correlation (p : X → X → A → A → ℝ) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Fintype m) (_ : DecidableEq m)
    (ρ : Matrix (n × m) (n × m) ℂ) (P : X → A → Matrix n n ℂ) (R : X → A → Matrix m m ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ IsPVM P ∧ IsPVM R ∧
      ∀ x y a b, p x y a b = (ρ * (P x a ⊗ₖ R y b)).trace.re

/-! ### Moments -/

theorem conjTranspose_kron {n m k l : Type*} (P : Matrix n k ℂ) (R : Matrix m l ℂ) :
    (P ⊗ₖ R)ᴴ = Pᴴ ⊗ₖ Rᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

section Moments
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The expectation of `(A p * A q) ⊗ (B r * B s)`. -/
noncomputable def expect (ρ : Matrix (n × m) (n × m) ℂ) (P : ℕ → Matrix n n ℂ)
    (R : ℕ → Matrix m m ℂ) (p q r s : ℕ) : ℝ :=
  (ρ * ((P p * P q) ⊗ₖ (R r * R s))).trace.re

theorem moments {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) {P : ℕ → Matrix n n ℂ}
    {R : ℕ → Matrix m m ℂ} (hP : ∀ i, (P i)ᴴ = P i) (hR : ∀ i, (R i)ᴴ = R i)
    (hP2 : ∀ i, P i * P i = P i) (hR2 : ∀ i, R i * R i = R i) (hP0 : P 0 = 1) (hR0 : R 0 = 1)
    (hP3 : P 2 * P 3 = 0) (hR3 : R 2 * R 3 = 0) : Sos.Moments (expect ρ P R) where
  symm p q r s := by
    unfold expect
    have h : ((ρ * ((P p * P q) ⊗ₖ (R r * R s))).trace) =
        star ((ρ * ((P q * P p) ⊗ₖ (R s * R r))).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.1.eq,
        conjTranspose_kron, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hP, hP, hR, hR, Matrix.trace_mul_comm]
    rw [h, Complex.star_def, Complex.conj_re]
  idem₁ p r s := by unfold expect; rw [hP2, hP0, Matrix.mul_one]
  idem₂ p q r := by unfold expect; rw [hR2, hR0, Matrix.mul_one]
  one₁ q r s := by unfold expect; rw [hP0, Matrix.mul_one, Matrix.one_mul]
  one₂ p q s := by unfold expect; rw [hR0, Matrix.mul_one, Matrix.one_mul]
  orth₁ r s := by unfold expect; rw [hP3]; simp
  orth₂ p q := by unfold expect; rw [hR3]; simp
  pos k u v c := by
    set V : Matrix (n × m) (n × m) ℂ := ∑ i, (c i : ℂ) • (P (u i) ⊗ₖ R (v i)) with hV
    have hVh : Vᴴ = V := by
      rw [hV, Matrix.conjTranspose_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, conjTranspose_kron, hP, hR]
      simp
    have h1 : 0 ≤ (ρ * (Vᴴ * V)).trace :=
      trace_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self V)
    have h2 : (ρ * (Vᴴ * V)).trace = ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) *
        (ρ * ((P (u i) * P (u j)) ⊗ₖ (R (v i) * R (v j)))).trace := by
      rw [hVh, hV, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_kronecker_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul]
      push_cast; ring
    have h3 := (Complex.le_def.1 h1).1
    rw [h2] at h3
    simp only [Complex.zero_re, Complex.re_sum, Complex.re_ofReal_mul] at h3
    exact h3

end Moments

/-! ### Elementary bounds -/

/-- The sum of the probabilities that both agents reach `a`, for the two ways to assign the
starts `x` and `y`. -/
def both (p : X → X → A → A → ℝ) (x y : X) (a : A) : ℝ := p x y a a + p y x a a

/-- What we use about a correlation: nonnegative numbers with consistent marginals. -/
structure Marginals (p : X → X → A → A → ℝ) (α β : X → A → ℝ) : Prop where
  nonneg : ∀ x y a b, 0 ≤ p x y a b
  left : ∀ x y a, ∑ b, p x y a b = α x a
  right : ∀ x y b, ∑ a, p x y a b = β y b
  total₁ : ∀ x, ∑ a, α x a = 1
  total₂ : ∀ y, ∑ b, β y b = 1

theorem pair_le_sum {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) {a b : A} (h : a ≠ b) :
    f a + f b ≤ ∑ c, f c := by
  rw [← sum_pair h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hf c

theorem triple_le_sum {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) {a b c : A} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : b ≠ c) : f a + f b + f c ≤ ∑ c, f c := by
  have : f a + f b + f c = ∑ i ∈ {a, b, c}, f i := by
    rw [sum_insert (by simp [h1, h2]), sum_pair h3]; ring
  rw [this]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hf c

namespace Marginals
variable {p : X → X → A → A → ℝ} {α β : X → A → ℝ} (h : Marginals p α β)
include h

theorem le_left (x y : X) (a b : A) : p x y a b ≤ α x a := by
  rw [← h.left x y a]
  exact single_le_sum (f := fun b => p x y a b) (fun b _ => h.nonneg x y a b) (mem_univ b)

theorem le_right (x y : X) (a b : A) : p x y a b ≤ β y b := by
  rw [← h.right x y b]
  exact single_le_sum (f := fun a => p x y a b) (fun a _ => h.nonneg x y a b) (mem_univ a)

theorem left_nonneg (x : X) (a : A) : 0 ≤ α x a := by
  rw [← h.left x x a]; exact sum_nonneg fun b _ => h.nonneg _ _ _ _

theorem right_nonneg (x : X) (a : A) : 0 ≤ β x a := by
  rw [← h.right x x a]; exact sum_nonneg fun b _ => h.nonneg _ _ _ _

theorem both_nonneg (x y : X) (a : A) : 0 ≤ both p x y a :=
  add_nonneg (h.nonneg _ _ _ _) (h.nonneg _ _ _ _)

theorem both_comm (x y : X) (a : A) : both p x y a = both p y x a := add_comm _ _

theorem left_le_one (x : X) (a : A) : α x a ≤ 1 := by
  rw [← h.total₁ x]; exact single_le_sum (fun b _ => h.left_nonneg x b) (mem_univ a)

theorem right_le_one (x : X) (a : A) : β x a ≤ 1 := by
  rw [← h.total₂ x]; exact single_le_sum (fun b _ => h.right_nonneg x b) (mem_univ a)

theorem both_le_two (x y : X) (a : A) : both p x y a ≤ 2 := by
  unfold both
  linarith [h.le_left x y a a, h.le_left y x a a, h.left_le_one x a, h.left_le_one y a]

/-- Two pairs that share a start and have different destinations. -/
theorem star_le_two (x y y' : X) {a a' : A} (ha : a ≠ a') :
    both p x y a + both p x y' a' ≤ 2 := by
  unfold both
  have h1 := pair_le_sum (h.left_nonneg x) ha
  have h2 := pair_le_sum (h.right_nonneg x) ha
  rw [h.total₁] at h1
  rw [h.total₂] at h2
  linarith [h.le_left x y a a, h.le_right y x a a, h.le_left x y' a' a', h.le_right y' x a' a']

/-- Agent 1 reaches `c` and agent 2 reaches `d`, compared with the event that neither gives
the outcomes `a` and `b`. -/
theorem le_neither (x y : X) {a b c : A} (hac : a ≠ c) (hbc : b ≠ c) :
    p x y c c ≤ 1 - α x a - β y b + p x y a b := by
  have h1 := pair_le_sum (f := fun e => α x e - p x y e b)
    (fun e => sub_nonneg.2 (h.le_left x y e b)) hac
  have h2 := pair_le_sum (fun e => h.nonneg x y c e) hbc
  rw [sum_sub_distrib, h.total₁, h.right] at h1
  rw [h.left] at h2
  dsimp only at h1
  linarith

theorem le_rest_left (x y : X) {a b₁ b₂ : A} (h1 : a ≠ b₁) (h2 : a ≠ b₂) (h3 : b₁ ≠ b₂) :
    p x y a a ≤ β y a - p x y b₁ a - p x y b₂ a := by
  have := triple_le_sum (fun e => h.nonneg x y e a) h1 h2 h3
  rw [h.right] at this
  linarith

theorem le_rest_right (x y : X) {a b₁ b₂ : A} (h1 : a ≠ b₁) (h2 : a ≠ b₂) (h3 : b₁ ≠ b₂) :
    p x y a a ≤ α x a - p x y a b₁ - p x y a b₂ := by
  have := triple_le_sum (fun e => h.nonneg x y a e) h1 h2 h3
  rw [h.left] at this
  linarith

end Marginals

/-! ### The critical configuration -/

/-- The five projections used in the central inequality. -/
def five {n : Type*} [DecidableEq n] (P : X → A → Matrix n n ℂ) (h k m₁ m₂ : X) (a b₁ b₂ : A) :
    ℕ → Matrix n n ℂ
  | 1 => P h a
  | 2 => P k b₁
  | 3 => P k b₂
  | 4 => P m₁ b₁
  | 5 => P m₂ b₂
  | _ => 1

theorem five_spec {n : Type*} [Fintype n] [DecidableEq n] {P : X → A → Matrix n n ℂ}
    (hP : IsPVM P) (h k m₁ m₂ : X) (a : A) {b₁ b₂ : A} (hb : b₁ ≠ b₂) :
    (∀ i, (five P h k m₁ m₂ a b₁ b₂ i)ᴴ = five P h k m₁ m₂ a b₁ b₂ i) ∧
    (∀ i, five P h k m₁ m₂ a b₁ b₂ i * five P h k m₁ m₂ a b₁ b₂ i =
      five P h k m₁ m₂ a b₁ b₂ i) ∧
    five P h k m₁ m₂ a b₁ b₂ 2 * five P h k m₁ m₂ a b₁ b₂ 3 = 0 := by
  refine ⟨fun i => ?_, fun i => ?_, hP.orth _ _ _ hb⟩
  · unfold five; split <;> first | exact hP.herm _ _ | exact Matrix.conjTranspose_one
  · unfold five; split <;> first | exact hP.idem _ _ | exact Matrix.mul_one _

theorem Correlation.exists_moments {p : X → X → A → A → ℝ} (hp : Correlation p) :
    ∃ α β, Marginals p α β ∧ ∀ (h k m₁ m₂ : X) (a b₁ b₂ : A), b₁ ≠ b₂ →
      ∃ φ, Sos.Moments φ ∧ φ 0 0 0 0 = 1 ∧
        (φ 1 0 0 0 = α h a ∧ φ 4 0 0 0 = α m₁ b₁ ∧ φ 5 0 0 0 = α m₂ b₂) ∧
        (φ 0 0 1 0 = β h a ∧ φ 0 0 4 0 = β m₁ b₁ ∧ φ 0 0 5 0 = β m₂ b₂) ∧
        (φ 1 0 2 0 = p h k a b₁ ∧ φ 1 0 3 0 = p h k a b₂ ∧ φ 2 0 1 0 = p k h b₁ a ∧
          φ 3 0 1 0 = p k h b₂ a) ∧
        (φ 1 0 4 0 = p h m₁ a b₁ ∧ φ 4 0 1 0 = p m₁ h b₁ a ∧ φ 1 0 5 0 = p h m₂ a b₂ ∧
          φ 5 0 1 0 = p m₂ h b₂ a) ∧
        φ 4 0 2 0 = p m₁ k b₁ b₁ ∧ φ 2 0 4 0 = p k m₁ b₁ b₁ ∧ φ 5 0 3 0 = p m₂ k b₂ b₂ ∧
          φ 3 0 5 0 = p k m₂ b₂ b₂ := by
  obtain ⟨n, m, _, _, _, _, ρ, P, R, hρ, htr, hP, hR, e⟩ := hp
  have hpos : ∀ {k : Type} [Fintype k] [DecidableEq k] {S : X → A → Matrix k k ℂ},
      IsPVM S → ∀ x a, (S x a).PosSemidef := by
    intro k _ _ S hS x a
    have : S x a = (S x a)ᴴ * S x a := by rw [hS.herm, hS.idem]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨fun x a => (ρ * (P x a ⊗ₖ (1 : Matrix m m ℂ))).trace.re,
    fun y b => (ρ * ((1 : Matrix n n ℂ) ⊗ₖ R y b)).trace.re, ⟨fun x y a b => ?_, fun x y a => ?_,
      fun x y b => ?_, fun x => ?_, fun y => ?_⟩, fun h k m₁ m₂ a b₁ b₂ hb => ?_⟩
  · rw [e]
    have : P x a ⊗ₖ R y b = (P x a ⊗ₖ R y b)ᴴ * (P x a ⊗ₖ R y b) := by
      rw [conjTranspose_kron, ← Matrix.mul_kronecker_mul, hP.herm, hR.herm, hP.idem,
        hR.idem]
    rw [this]
    exact (Complex.le_def.1 (trace_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self _))).1
  · simp only [e, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    rw [← hR.total y]
    congr 3
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_sum]
  · simp only [e, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    rw [← hP.total x]
    congr 3
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, sum_mul]
  · simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have : ∑ a, P x a ⊗ₖ (1 : Matrix m m ℂ) = 1 := by
      rw [← Matrix.one_kronecker_one, ← hP.total x]
      ext i j
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, sum_mul]
    rw [this, Matrix.mul_one, htr, Complex.one_re]
  · simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have : ∑ b, (1 : Matrix n n ℂ) ⊗ₖ R y b = 1 := by
      rw [← Matrix.one_kronecker_one, ← hR.total y]
      ext i j
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_sum]
    rw [this, Matrix.mul_one, htr, Complex.one_re]
  · obtain ⟨hP1, hP2, hP3⟩ := five_spec hP h k m₁ m₂ a hb
    obtain ⟨hR1, hR2, hR3⟩ := five_spec hR h k m₁ m₂ a hb
    refine ⟨expect ρ (five P h k m₁ m₂ a b₁ b₂) (five R h k m₁ m₂ a b₁ b₂),
      moments hρ hP1 hR1 hP2 hR2 rfl rfl hP3 hR3, ?_⟩
    simp only [e, expect, five, Matrix.mul_one, Matrix.one_kronecker_one, htr, Complex.one_re,
      and_self]

/-- The inequality behind the uniform bound, in terms of probabilities. The start `h` uses the
destinations `a` and `c`, the start `k` uses `a`, `b₁` and `b₂`. -/
theorem Correlation.critical {p : X → X → A → A → ℝ} (hp : Correlation p) (h k l m₁ m₂ : X)
    {a b₁ b₂ c : A} (h1 : a ≠ b₁) (h2 : a ≠ b₂) (h3 : b₁ ≠ b₂) (h4 : a ≠ c) (h5 : b₁ ≠ c)
    (h6 : b₂ ≠ c) :
    both p l h a + both p h k a + (both p k m₁ b₁ + both p k m₂ b₂ + both p h m₁ c +
      both p h m₂ c) ≤ (24 + 8 * √2) / 7 ∧
    both p l h a + both p h k a + 2 * (both p k m₁ b₁ + both p k m₂ b₂ + both p h m₁ c +
      both p h m₂ c) ≤ 60 / 7 := by
  obtain ⟨α, β, hm, H⟩ := hp.exists_moments
  obtain ⟨φ, hφ, e0, ⟨a1, a4, a5⟩, ⟨b1, b4, b5⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩, f1, f2, f3,
    f4⟩ := H h k m₁ m₂ a b₁ b₂ h3
  have u := Sos.core_uniform hφ
  have v := Sos.core_biased hφ
  unfold Sos.core at u v
  rw [e0, a1, a4, a5, b1, b4, b5, c1, c2, c3, c4, d1, d2, d3, d4, f1, f2, f3, f4] at u v
  unfold both
  have g1 := hm.le_right l h a a
  have g2 := hm.le_left h l a a
  have g3 := hm.le_rest_right h k h1 h2 h3
  have g4 := hm.le_rest_left k h h1 h2 h3
  have g5 := hm.le_neither h m₁ h4 h5
  have g6 := hm.le_neither m₁ h h5 h4
  have g7 := hm.le_neither h m₂ h4 h6
  have g8 := hm.le_neither m₂ h h6 h4
  constructor <;> linarith

end Rendezvous
