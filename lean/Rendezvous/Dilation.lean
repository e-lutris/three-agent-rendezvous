import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Complex.BigOperators

/-!
# General measurements as projective measurements

Naimark's theorem for a finite family of measurements: they all become projective after one
isometry `J` into a larger space.
-/

open Finset Matrix
open scoped BigOperators ComplexOrder

set_option linter.unusedSectionVars false

namespace Rendezvous

/-- A family of projective measurements. -/
structure IsPVM {X A n : Type*} [Fintype A] [Fintype n] [DecidableEq n]
    (P : X → A → Matrix n n ℂ) : Prop where
  herm : ∀ x a, (P x a)ᴴ = P x a
  idem : ∀ x a, P x a * P x a = P x a
  orth : ∀ x a b, a ≠ b → P x a * P x b = 0
  total : ∀ x, ∑ a, P x a = 1

variable {X A : Type*} [Fintype A] [DecidableEq A]

section
variable {d : ℕ}

/-- The isometry `φ ↦ ∑ S a φ ⊗ a`. -/
def isom (S : A → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × A) (Fin d) ℂ :=
  fun p j => S p.2 p.1 j

theorem isom_mul_isom (S : A → Matrix (Fin d) (Fin d) ℂ) (h : ∑ a, (S a)ᴴ * S a = 1) :
    (isom S)ᴴ * isom S = 1 := by
  rw [← h]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]
  exact sum_congr rfl fun a _ => rfl

/-- A unitary matrix that extends `isom S`. -/
noncomputable def unit (S : A → Matrix (Fin d) (Fin d) ℂ) :
    Matrix ((Fin d × A) ⊕ Fin d) (Fin d ⊕ (Fin d × A)) ℂ :=
  Matrix.fromBlocks (isom S) (1 - isom S * (isom S)ᴴ) 0 (-(isom S)ᴴ)

theorem proj_sq {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {W : Matrix m k ℂ} (h : Wᴴ * W = 1) :
    (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
  have : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h, Matrix.one_mul]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, this]; simp

theorem unit_conj_mul (S : A → Matrix (Fin d) (Fin d) ℂ) (h : ∑ a, (S a)ᴴ * S a = 1) :
    (unit S)ᴴ * unit S = 1 := by
  have h1 := isom_mul_isom S h
  have h2 : (isom S)ᴴ * (1 - isom S * (isom S)ᴴ) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h1]; simp
  have h3 : (1 - isom S * (isom S)ᴴ) * isom S = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h1]; simp
  have h4 := proj_sq h1
  unfold unit
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
    h1, h2, h3, h4]
  simp

theorem unit_mul_conj (S : A → Matrix (Fin d) (Fin d) ℂ) (h : ∑ a, (S a)ᴴ * S a = 1) :
    unit S * (unit S)ᴴ = 1 := by
  have h1 := isom_mul_isom S h
  have h2 : (isom S)ᴴ * (1 - isom S * (isom S)ᴴ) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h1]; simp
  have h3 : (1 - isom S * (isom S)ᴴ) * isom S = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h1]; simp
  have h4 := proj_sq h1
  unfold unit
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
    h1, h4, Matrix.mul_neg, Matrix.neg_mul, h2, h3]
  simp

/-- The outcome that a basis vector belongs to. The second summand goes to the outcome `a₀`. -/
def label (a₀ : A) : (Fin d × A) ⊕ Fin d → A := Sum.elim Prod.snd fun _ => a₀

/-- The projection on the outcome `a`. -/
def outcome (a₀ a : A) : Matrix ((Fin d × A) ⊕ Fin d) ((Fin d × A) ⊕ Fin d) ℂ :=
  Matrix.diagonal fun p => if label a₀ p = a then 1 else 0

theorem outcome_herm (a₀ a : A) : (outcome (d := d) a₀ a)ᴴ = outcome a₀ a := by
  unfold outcome
  rw [Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun p => ?_)
  rw [Pi.star_apply]; split_ifs <;> simp

theorem outcome_mul (a₀ a b : A) :
    outcome (d := d) a₀ a * outcome a₀ b = if a = b then outcome a₀ a else 0 := by
  unfold outcome
  rw [Matrix.diagonal_mul_diagonal]
  split_ifs with h
  · subst h; refine congrArg Matrix.diagonal (funext fun p => ?_); split_ifs <;> simp
  · rw [← Matrix.diagonal_zero]; refine congrArg Matrix.diagonal (funext fun p => ?_)
    by_cases h1 : label a₀ p = a
    · rw [if_neg fun h2 => h (h1.symm.trans h2), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The inclusion of the original space. -/
def incl : Matrix (Fin d ⊕ (Fin d × A)) (Fin d) ℂ := fun p j =>
  Sum.elim (fun i => if i = j then 1 else 0) (fun _ => 0) p

theorem unit_mul_incl (S : A → Matrix (Fin d) (Fin d) ℂ) :
    unit S * incl = fun p j => Sum.elim (fun q => isom S q j) (fun _ => 0) p := by
  ext p j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases p with p | p <;> simp [unit, incl]

theorem outcome_sum (a₀ : A) : ∑ a, outcome (d := d) a₀ a = 1 := by
  ext p q
  rw [Matrix.sum_apply]
  by_cases h : p = q
  · subst h; simp [outcome]
  · simp [outcome, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

end

/-- **Naimark's theorem** for a family of measurements with finitely many outcomes. -/
theorem exists_dilation {d : ℕ} [Nonempty A] {M : X → A → Matrix (Fin d) (Fin d) ℂ}
    (hpos : ∀ x a, (M x a).PosSemidef) (hsum : ∀ x, ∑ a, M x a = 1) :
    ∃ (J : Matrix (Fin d ⊕ (Fin d × A)) (Fin d) ℂ)
      (P : X → A → Matrix (Fin d ⊕ (Fin d × A)) (Fin d ⊕ (Fin d × A)) ℂ),
      IsPVM P ∧ ∀ x a, Jᴴ * P x a * J = M x a := by
  choose S hS using fun x a => Matrix.posSemidef_iff_eq_transpose_mul_self.1 (hpos x a)
  have h : ∀ x, ∑ a, (S x a)ᴴ * S x a = 1 := fun x => by rw [← hsum x]; simp only [hS]
  let a₀ : A := Classical.arbitrary A
  refine ⟨incl, fun x a => (unit (S x))ᴴ * outcome a₀ a * unit (S x),
    ⟨fun x a => ?_, fun x a => ?_, fun x a b hab => ?_, fun x => ?_⟩, fun x a => ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, outcome_herm,
      Matrix.mul_assoc]
  · calc _ = (unit (S x))ᴴ * (outcome a₀ a * (unit (S x) * (unit (S x))ᴴ) * outcome a₀ a) *
          unit (S x) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [unit_mul_conj _ (h x), Matrix.mul_one, outcome_mul, if_pos rfl]
  · calc _ = (unit (S x))ᴴ * (outcome a₀ a * (unit (S x) * (unit (S x))ᴴ) * outcome a₀ b) *
          unit (S x) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [unit_mul_conj _ (h x), Matrix.mul_one, outcome_mul, if_neg hab]; simp
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, outcome_sum, Matrix.mul_one, unit_conj_mul _ (h x)]
  · set K : Matrix ((Fin d × A) ⊕ Fin d) (Fin d) ℂ :=
      fun p j => Sum.elim (fun q => isom (S x) q j) (fun _ => 0) p with hK
    have e : unit (S x) * incl = K := unit_mul_incl (S x)
    have e2 : inclᴴ * ((unit (S x))ᴴ * outcome a₀ a * unit (S x)) * incl =
        Kᴴ * outcome a₀ a * K := by
      rw [← e, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e2, hS]
    unfold outcome
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [hK, label, Matrix.conjTranspose_apply, Sum.elim_inl, Sum.elim_inr, mul_zero,
      sum_const_zero, add_zero, Fintype.sum_prod_type_right]
    rw [sum_eq_single a]
    · exact sum_congr rfl fun k _ => by simp [isom]
    · intro b _ hb; exact sum_eq_zero fun k _ => by simp [hb]
    · simp

end Rendezvous
