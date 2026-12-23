import Rendezvous.Fano
import Rendezvous.Quantum
import Mathlib.Tactic.LinearCombination

/-!
# The quantum strategy on the map with seven vertices (Theorem 1(b) and (c))

The state is `p (e₀ ⊗ e₁ + e₁ ⊗ e₀) + r e₂ ⊗ e₂`. In the notation of the paper,
`p = α / √2` and `r = β`. The vectors are `v± = (c, 0, ± s)` and `w± = (0, 1, ± 1) / √2`.
-/

open Finset Matrix
open scoped BigOperators

namespace Rendezvous.Fano

noncomputable section

/-- The projection onto `(c, 0, s)`. -/
def V (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c * c, 0, c * s; 0, 0, 0; c * s, 0, s * s]
/-- The projection onto `(0, 1, 1)`. -/
def Wp : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1/2, 1/2; 0, 1/2, 1/2]
/-- The projection onto `(0, 1, -1)`. -/
def Wm : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1/2, -1/2; 0, -1/2, 1/2]
/-- The projection onto `e₀`. -/
def E0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
/-- The projection onto `e₁`. -/
def E1 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]
/-- The identity, written out. -/
def I3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The measurements of agents 1 and 2 (Table 1). -/
def meas (c s : ℝ) : Fin 7 → Fin 7 → Matrix (Fin 3) (Fin 3) ℝ
  | 0, 1 => V c (-s)
  | 0, 0 => I3 - V c (-s)
  | 1, 2 => V c s
  | 1, 0 => I3 - V c s
  | 2, 5 => I3
  | 3, 4 => E1
  | 3, 0 => I3 - E1
  | 4, 4 => I3
  | 5, 5 => I3
  | 6, 4 => E0
  | 6, 2 => Wp
  | 6, 1 => Wm
  | _, _ => 0

/-- The moves of agent 3 (Table 1). -/
def third : Fin 7 → Fin 7 := ![0, 0, 1, 5, 4, 2, 4]

theorem I3_eq : I3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [I3]

/-- A property of all measurement operators can be checked on the list. -/
theorem meas_ind {Q : Matrix (Fin 3) (Fin 3) ℝ → Prop} (c s : ℝ) (h0 : Q 0) (h1 : Q I3)
    (h2 : Q (V c s)) (h3 : Q (V c (-s))) (h4 : Q (I3 - V c s)) (h5 : Q (I3 - V c (-s)))
    (h6 : Q E0) (h7 : Q E1) (h8 : Q (I3 - E1)) (h9 : Q Wp) (h10 : Q Wm) (x a : Fin 7) :
    Q (meas c s x a) := by
  fin_cases x <;> fin_cases a <;> assumption

/-- The strategy as real data. -/
def data (p r c s : ℝ) (hp : 2 * p ^ 2 + r ^ 2 = 1) (hc : c ^ 2 + s ^ 2 = 1) :
    PairData M7.N where
  ψ := ![![0, p, 0], ![p, 0, 0], ![0, 0, r]]
  E := meas c s
  g := third
  norm := by simp [Fin.sum_univ_three]; linear_combination hp
  symm := by
    refine meas_ind (Q := fun B => Bᵀ = B) c s ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [I3, V, E0, E1, Wp, Wm]
  idem := by
    have hc' : ∀ t : ℝ, t = s ∨ t = -s → V c t * V c t = V c t := by
      intro t ht
      have h2 : c ^ 2 + t ^ 2 = 1 := by rcases ht with rfl | rfl <;> simpa using hc
      have e1 : c * c * (c * c) + c * t * (c * t) = c * c := by linear_combination c ^ 2 * h2
      have e2 : c * c * (c * t) + c * t * (t * t) = c * t := by linear_combination c * t * h2
      have e3 : c * t * (c * c) + t * t * (c * t) = c * t := by linear_combination c * t * h2
      have e4 : c * t * (c * t) + t * t * (t * t) = t * t := by linear_combination t ^ 2 * h2
      unfold V; rw [Matrix.mul_fin_three]; simp [e1, e2, e3, e4]
    have hsub : ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B * B = B → (I3 - B) * (I3 - B) = I3 - B := by
      intro B hB
      rw [I3_eq, sub_mul, mul_sub, mul_sub, hB]; simp
    have h0 : E0 * E0 = E0 := by unfold E0; rw [Matrix.mul_fin_three]; norm_num
    have h1 : E1 * E1 = E1 := by unfold E1; rw [Matrix.mul_fin_three]; norm_num
    have h2 : Wp * Wp = Wp := by unfold Wp; rw [Matrix.mul_fin_three]; norm_num
    have h3 : Wm * Wm = Wm := by unfold Wm; rw [Matrix.mul_fin_three]; norm_num
    exact meas_ind (Q := fun B => B * B = B) c s (by simp) (by rw [I3_eq]; simp)
      (hc' _ (.inl rfl)) (hc' _ (.inr rfl)) (hsub _ (hc' _ (.inl rfl)))
      (hsub _ (hc' _ (.inr rfl))) h0 h1 (hsub _ h1) h2 h3
  total := by
    intro x
    rw [← I3_eq]
    fin_cases x <;> simp only [Fin.sum_univ_seven] <;> simp [meas]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [E0, Wp, Wm, I3]
  legal := by
    intro x a h
    revert h
    fin_cases x <;> fin_cases a <;> first | (intro _; rfl) | (intro h; exact absurd (by decide) h)
  third := by decide

/-- The two orders of the other two starts, for every start `z` of agent 3. -/
def tuples : Fin 7 × Bool → Fin 3 → Fin 7
  | (0, false) => ![1, 3, 0] | (0, true) => ![3, 1, 0]
  | (1, false) => ![0, 3, 1] | (1, true) => ![3, 0, 1]
  | (2, false) => ![0, 6, 2] | (2, true) => ![6, 0, 2]
  | (3, false) => ![2, 5, 3] | (3, true) => ![5, 2, 3]
  | (4, false) => ![3, 6, 4] | (4, true) => ![6, 3, 4]
  | (5, false) => ![1, 6, 5] | (5, true) => ![6, 1, 5]
  | (6, false) => ![3, 4, 6] | (6, true) => ![4, 3, 6]

theorem tuples_injective : Function.Injective tuples := by decide

theorem tuples_spec : ∀ x : Fin 3 → Fin 7, Function.Injective x →
    third (x 2) ∈ M7.N (x 0) → third (x 2) ∈ M7.N (x 1) → x ∈ univ.image tuples := by
  decide +kernel

theorem tuples_inj : ∀ q, Function.Injective (tuples q) := by decide

/-- The score of the family, equation (7) of the paper. -/
theorem score_family (p r c s : ℝ) (hp : 2 * p ^ 2 + r ^ 2 = 1) (hc : c ^ 2 + s ^ 2 = 1) :
    score .distinct (data p r c s hp hc).behaviour =
      2 * p ^ 2 * (6 + c ^ 2) + r ^ 2 * (4 + 2 * c ^ 2) + 4 * p * r * c * s := by
  rw [PairData.score_eq]
  have e : (∑ x : Fin 3 → Fin 7 with Function.Injective x,
      (data p r c s hp hc).pair (x 0) (x 1) (third (x 2)) (third (x 2))) =
      ∑ x ∈ univ.image tuples,
        (data p r c s hp hc).pair (x 0) (x 1) (third (x 2)) (third (x 2)) := by
    symm
    refine sum_subset (fun x hx => ?_) fun x hx hx' => ?_
    · obtain ⟨q, -, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨mem_univ _, tuples_inj q⟩
    · by_cases h0 : third (x 2) ∈ M7.N (x 0)
      · refine PairData.pair_eq_zero_right _ fun h1 => hx' ?_
        exact tuples_spec x (mem_filter.1 hx).2 h0 h1
      · exact PairData.pair_eq_zero_left _ h0
  change (∑ x : Fin 3 → Fin 7 with Function.Injective x,
      (data p r c s hp hc).pair (x 0) (x 1) (third (x 2)) (third (x 2))) = _
  rw [e, sum_image fun a _ b _ h => tuples_injective h, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_seven, Fintype.sum_bool, PairData.pair, Fin.sum_univ_three]
  simp [tuples, third, data, meas, V, E0, E1, Wp, Wm, I3]
  linear_combination (-2 * r ^ 2) * hc

end

end Rendezvous.Fano
