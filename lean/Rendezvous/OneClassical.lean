import Rendezvous.Bipartite
import Rendezvous.Classical

/-!
# Three agents, one of them classical

A strategy in which agent 3 has a system of dimension 1 is a correlation of agents 1 and 2 and
an independent random move of agent 3 (`exists_correlation`). By symmetry it does not matter
which agent is classical (`QuantumStrategy.perm`).
-/

open Finset Matrix
open scoped BigOperators ComplexOrder Kronecker

set_option linter.unusedSectionVars false

namespace Rendezvous

variable {r : ℕ}

section
variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {N : X → Finset A}

/-- The behaviour of a quantum strategy. -/
noncomputable def QuantumStrategy.prob (Q : QuantumStrategy r N) : Behaviour r X A :=
  fun x a => (Q.born x a).re

/-- The basis vectors of agents 1 and 2, as basis vectors of three systems. -/
def pairEquiv (d : Fin 3 → ℕ) (h : d 2 = 1) : (Fin (d 0) × Fin (d 1)) ≃ ∀ i, Fin (d i) where
  toFun p := fun
    | 0 => p.1
    | 1 => p.2
    | 2 => ⟨0, by omega⟩
  invFun p := (p 0, p 1)
  left_inv _ := rfl
  right_inv p := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact Fin.ext (by have := (p 2).isLt; simp; omega)

theorem isometry_of_dilation {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    {M : X → A → Matrix (Fin d) (Fin d) ℂ} (hsum : ∀ x, ∑ a, M x a = 1) (x : X)
    {J : Matrix n (Fin d) ℂ} {P : X → A → Matrix n n ℂ} (hP : IsPVM P)
    (hJ : ∀ x a, Jᴴ * P x a * J = M x a) : Jᴴ * J = 1 := by
  rw [← hsum x]
  simp only [← hJ]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hP.total, Matrix.mul_one]

theorem diag_nonneg {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : M.PosSemidef) (i : n) : 0 ≤ M i i := by
  obtain ⟨S, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.1 h
  rw [Matrix.mul_apply]
  exact sum_nonneg fun j _ => by
    rw [Matrix.conjTranspose_apply]; exact star_mul_self_nonneg _

/-- A strategy in which agent 3 has a system of dimension 1. -/
theorem exists_correlation [Nonempty X] [Nonempty A] (Q : QuantumStrategy 3 N)
    (h : Q.dim 2 = 1) : ∃ (p : X → X → A → A → ℝ) (m : X → A → ℝ), Correlation p ∧
      (∀ z c, 0 ≤ m z c) ∧ (∀ z, ∑ c, m z c = 1) ∧ (∀ z c, c ∉ N z → m z c = 0) ∧
      (∀ x y a b, a ∉ N x ∨ b ∉ N y → p x y a b = 0) ∧
      ∀ x a, Q.prob x a = p (x 0) (x 1) (a 0) (a 1) * m (x 2) (a 2) := by
  let o : Fin (Q.dim 2) := ⟨0, by omega⟩
  let e := pairEquiv Q.dim h
  let σ : Matrix (Fin (Q.dim 0) × Fin (Q.dim 1)) (Fin (Q.dim 0) × Fin (Q.dim 1)) ℂ :=
    Q.ρ.submatrix e e
  have hσ : σ.PosSemidef := Q.state_pos.submatrix e
  have hσt : σ.trace = 1 := by
    rw [← Q.state_trace]; exact e.sum_comp fun p => Q.ρ p p
  have hborn : ∀ x a, Q.born x a =
      (σ * (Q.M 0 (x 0) (a 0) ⊗ₖ Q.M 1 (x 1) (a 1))).trace * Q.M 2 (x 2) (a 2) o o := by
    intro x a
    unfold QuantumStrategy.born Matrix.trace
    rw [← e.sum_comp, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp,
      sum_mul]
    refine sum_congr rfl fun q _ => ?_
    unfold tensor
    rw [Fin.prod_univ_three]
    exact (mul_assoc (Q.ρ (e p) (e q)) _ _).symm
  obtain ⟨J, P, hP, hJ⟩ := exists_dilation (Q.meas_pos 0) (Q.meas_sum 0)
  obtain ⟨K, R, hR, hK⟩ := exists_dilation (Q.meas_pos 1) (Q.meas_sum 1)
  have x₀ : X := Classical.arbitrary X
  have hJJ := isometry_of_dilation (Q.meas_sum 0) x₀ hP hJ
  have hKK := isometry_of_dilation (Q.meas_sum 1) x₀ hR hK
  have hpos : ∀ z c, 0 ≤ Q.M 2 z c o o := fun z c => diag_nonneg (Q.meas_pos 2 z c) o
  have htr : ∀ x y a b, ((J ⊗ₖ K) * σ * (J ⊗ₖ K)ᴴ * (P x a ⊗ₖ R y b)).trace =
      (σ * (Q.M 0 x a ⊗ₖ Q.M 1 y b)).trace := by
    intro x y a b
    rw [← hJ, ← hK, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← conjTranspose_kron]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  refine ⟨fun x y a b => (σ * (Q.M 0 x a ⊗ₖ Q.M 1 y b)).trace.re, fun z c => (Q.M 2 z c o o).re,
    ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
      (J ⊗ₖ K) * σ * (J ⊗ₖ K)ᴴ, P, R, hσ.mul_mul_conjTranspose_same _, ?_, hP, hR,
      fun x y a b => by rw [htr]⟩, fun z c => (Complex.le_def.1 (hpos z c)).1, fun z => ?_,
    fun z c hc => ?_, fun x y a b hab => ?_, fun x a => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, conjTranspose_kron,
      ← Matrix.mul_kronecker_mul, hJJ, hKK, Matrix.one_kronecker_one, Matrix.mul_one, hσt]
  · rw [← Complex.re_sum, ← Matrix.sum_apply, Q.meas_sum, Matrix.one_apply_eq, Complex.one_re]
  · dsimp only; rw [Q.meas_legal 2 z c hc]; rfl
  · rcases hab with ha | hb
    · dsimp only; rw [Q.meas_legal 0 x a ha]; simp
    · dsimp only; rw [Q.meas_legal 1 y b hb]; simp
  · unfold QuantumStrategy.prob
    rw [hborn, Complex.mul_re, ← (Complex.le_def.1 (hpos (x 2) (a 2))).2]
    simp

/-! ### Permutations of the agents -/

/-- The strategy in which agent `i` takes the part of agent `τ i`. -/
def QuantumStrategy.perm (Q : QuantumStrategy r N) (τ : Equiv.Perm (Fin r)) :
    QuantumStrategy r N where
  dim i := Q.dim (τ i)
  ρ := Q.ρ.submatrix (Equiv.piCongrLeft (fun i => Fin (Q.dim i)) τ)
    (Equiv.piCongrLeft (fun i => Fin (Q.dim i)) τ)
  M i := Q.M (τ i)
  state_pos := Q.state_pos.submatrix _
  state_trace := by
    rw [← Q.state_trace]
    exact (Equiv.piCongrLeft (fun i => Fin (Q.dim i)) τ).sum_comp fun p => Q.ρ p p
  meas_pos i := Q.meas_pos (τ i)
  meas_sum i := Q.meas_sum (τ i)
  meas_legal i := Q.meas_legal (τ i)

theorem QuantumStrategy.born_perm (Q : QuantumStrategy r N) (τ : Equiv.Perm (Fin r))
    (x : Fin r → X) (a : Fin r → A) :
    (Q.perm τ).born (fun i => x (τ i)) (fun i => a (τ i)) = Q.born x a := by
  unfold QuantumStrategy.born Matrix.trace
  rw [← (Equiv.piCongrLeft (fun i => Fin (Q.dim i)) τ).sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← (Equiv.piCongrLeft (fun i => Fin (Q.dim i)) τ).sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  change Q.ρ _ _ * _ = _
  congr 1
  unfold tensor
  refine Eq.trans ?_ (Equiv.prod_comp τ fun i => Q.M i (x i) (a i)
    (Equiv.piCongrLeft (fun i => Fin (Q.dim i)) τ q i)
    (Equiv.piCongrLeft (fun i => Fin (Q.dim i)) τ p i))
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  rfl

/-! ### Weighted scores -/

/-- The sum over the injective starting tuples of the probabilities to meet at `a`, times the
weight `v a`. -/
def weightedScore (v : A → ℕ) (P : Behaviour r X A) : ℝ :=
  ∑ x : Fin r → X with Function.Injective x, ∑ a : A, v a * P x fun _ => a

theorem weightedScore_one (P : Behaviour r X A) :
    weightedScore (fun _ => 1) P = score .distinct P := by
  unfold weightedScore score
  simp only [Nat.cast_one, one_mul]; rfl

theorem weightedScore_perm (v : A → ℕ) (Q : QuantumStrategy r N) (τ : Equiv.Perm (Fin r)) :
    weightedScore v (Q.perm τ).prob = weightedScore v Q.prob := by
  unfold weightedScore
  refine sum_nbij' (fun x i => x (τ.symm i)) (fun x i => x (τ i)) (fun x hx => ?_)
    (fun x hx => ?_) (fun x _ => ?_) (fun x _ => ?_) fun x _ => ?_
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.comp τ.symm.injective⟩
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.comp τ.injective⟩
  · funext i; simp
  · funext i; simp
  · refine sum_congr rfl fun a _ => ?_
    unfold QuantumStrategy.prob
    rw [← Q.born_perm τ]
    simp

/-- A bound for all strategies in which agent 3 is classical holds for all behaviours in which
some agent is classical. -/
theorem weightedScore_le_of_third {N : X → Finset A} {v : A → ℕ} {B : ℝ}
    (hB : ∀ Q : QuantumStrategy 3 N, Q.dim 2 = 1 → weightedScore v Q.prob ≤ B)
    {P : Behaviour 3 X A} (hP : IsOneClassical N .distinct P) : weightedScore v P ≤ B := by
  obtain ⟨n, w, Q, h0, h1, hd, hQ⟩ := hP
  have hQB : ∀ j, weightedScore v (Q j).prob ≤ B := by
    intro j
    obtain ⟨i, hi⟩ := hd j
    rw [← weightedScore_perm v (Q j) (Equiv.swap i 2)]
    refine hB _ ?_
    change (Q j).dim (Equiv.swap i 2 2) = 1
    rw [Equiv.swap_apply_right, hi]
  have e : weightedScore v P = ∑ j, w j * weightedScore v (Q j).prob := by
    have e1 : ∀ x ∈ univ.filter fun x : Fin 3 → X => Function.Injective x, ∀ a,
        (v a : ℝ) * P x (fun _ => a) = ∑ j, w j * (v a * (Q j).prob x fun _ => a) := by
      intro x hx a
      have := congrArg Complex.re (hQ x (mem_filter.1 hx).2 fun _ => a)
      rw [Complex.ofReal_re, Complex.re_sum] at this
      rw [this, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul]; unfold QuantumStrategy.prob; ring
    unfold weightedScore
    rw [sum_congr rfl fun x hx => sum_congr rfl fun a _ => e1 x hx a]
    simp only [mul_sum]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  rw [e]
  calc _ ≤ ∑ j, w j * B := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQB j) (h0 j)
    _ = B := by rw [← sum_mul, h1, one_mul]

/-- Classical behaviours are behaviours with a classical agent. -/
theorem IsClassical.isOneClassical (hr : 0 < r) {R : Rule} {P : Behaviour r X A}
    (hP : IsClassical N R P) : IsOneClassical N R P := by
  obtain ⟨w, h0, h1, h2, h3⟩ := hP
  obtain ⟨f0, hf0⟩ : ∃ f0 : Fin r → X → A, ∀ i x, f0 i x ∈ N x := by
    obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨f, h2 f hf⟩
  let ε := Fintype.equivFin (Fin r → X → A)
  let g : (Fin r → X → A) → Fin r → X → A := fun f => if ∀ i x, f i x ∈ N x then f else f0
  have hg : ∀ f i x, g f i x ∈ N x := by
    intro f i x; dsimp only [g]; split_ifs with h; exacts [h i x, hf0 i x]
  let D : (Fin r → X → A) → QuantumStrategy r N := fun f =>
    { dim := fun _ => 1
      ρ := 1
      M := fun i x a => if g f i x = a then 1 else 0
      state_pos := Matrix.PosSemidef.one
      state_trace := by rw [Matrix.trace_one]; simp
      meas_pos := fun i x a => by split_ifs; exacts [Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
      meas_sum := fun i x => by simp
      meas_legal := fun i x a ha => if_neg fun h : g f i x = a => ha (h ▸ hg f i x) }
  have hD : ∀ f x a, (D f).born x a = if (fun i => g f i (x i)) = a then 1 else 0 := by
    intro f x a
    unfold QuantumStrategy.born Matrix.trace
    rw [Fintype.sum_eq_single (fun _ => 0) fun p hp => absurd (Subsingleton.elim _ _) hp]
    change ((1 : Matrix (∀ _ : Fin r, Fin 1) (∀ _ : Fin r, Fin 1) ℂ) *
      tensor (d := fun _ => 1) fun i => if g f i (x i) = a i then 1 else 0) _ _ = _
    rw [Matrix.one_mul]
    unfold tensor
    change ∏ i, (if g f i (x i) = a i then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) 0 0 = _
    split_ifs with h
    · exact prod_eq_one fun i _ => by rw [if_pos (congrFun h i)]; rfl
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ i) (by rw [if_neg hi]; rfl)
  refine ⟨_, fun j => w (ε.symm j), fun j => D (ε.symm j), fun j => h0 _, ?_,
    fun j => ⟨⟨0, hr⟩, rfl⟩, fun x hx a => ?_⟩
  · rw [← h1]; exact ε.symm.sum_comp w
  · rw [h3 x hx a, ε.symm.sum_comp fun f => (w f : ℂ) * (D f).born x a]
    push_cast
    refine sum_congr rfl fun f _ => ?_
    rw [hD]
    by_cases hf : w f = 0
    · simp [hf]
    · have : g f = f := if_pos (h2 f hf)
      rw [this]; split_ifs <;> simp

end

end Rendezvous
