import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A checker for sums of squares

The upper bound for a classical third agent rests on one operator inequality. It is proved by
writing a multiple of the difference of the two sides as a sum of squares. This file contains
a program that checks such an identity, and the proof that the program is right.

Agent 1 has five projections, numbered 1 to 5, and 0 stands for the identity. The projections
2 and 3 are orthogonal. Agent 2 has five projections with the same relations. `Moments φ` says
that `φ p q r s` behaves like the expectation of `(A p * A q) ⊗ (B r * B s)`.

Coefficients are pairs `(a, b)` of integers and mean `a + b * √2`.
-/

open Finset
open scoped BigOperators

namespace Rendezvous.Sos

/-- The relations used by the checker. -/
structure Moments (φ : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  symm : ∀ p q r s, φ p q r s = φ q p s r
  idem₁ : ∀ p r s, φ p p r s = φ p 0 r s
  idem₂ : ∀ p q r, φ p q r r = φ p q r 0
  one₁ : ∀ q r s, φ 0 q r s = φ q 0 r s
  one₂ : ∀ p q s, φ p q 0 s = φ p q s 0
  orth₁ : ∀ r s, φ 2 3 r s = 0
  orth₂ : ∀ p q, φ p q 2 3 = 0
  /-- Positivity: the expectation of `V * V†` for a real combination `V` of the operators
  `A (u i) ⊗ B (v i)`. -/
  pos : ∀ (n : ℕ) (u v : Fin n → ℕ) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * φ (u i) (u j) (v i) (v j)

/-! ### Coefficients -/

/-- The real number `a + b √2`. -/
noncomputable def val (z : ℤ × ℤ) : ℝ := z.1 + z.2 * √2

/-- The product of two coefficients. -/
def mul (y z : ℤ × ℤ) : ℤ × ℤ := (y.1 * z.1 + 2 * (y.2 * z.2), y.1 * z.2 + y.2 * z.1)

/-- The sum of two coefficients. -/
def add (y z : ℤ × ℤ) : ℤ × ℤ := (y.1 + z.1, y.2 + z.2)

theorem val_mul (y z) : val (mul y z) = val y * val z := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold val mul; push_cast
  linear_combination (-(y.2 : ℝ) * z.2) * h

theorem val_add (y z) : val (add y z) = val y + val z := by
  unfold val add; push_cast; ring

/-- A test for `0 ≤ a + b √2`. -/
def nonneg (z : ℤ × ℤ) : Bool :=
  (decide (0 ≤ z.1) && (decide (0 ≤ z.2) || decide (2 * (z.2 * z.2) ≤ z.1 * z.1))) ||
    (decide (0 ≤ z.2) && decide (z.1 * z.1 ≤ 2 * (z.2 * z.2)))

theorem val_nonneg {z : ℤ × ℤ} (h : nonneg z = true) : 0 ≤ val z := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  unfold nonneg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold val
  rcases h with ⟨ha, hb | hb⟩ | ⟨hb, ha⟩
  · have ha' : (0 : ℝ) ≤ z.1 := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ z.2 := by exact_mod_cast hb
    positivity
  · have ha' : (0 : ℝ) ≤ z.1 := by exact_mod_cast ha
    have hb' : 2 * ((z.2 : ℝ) * z.2) ≤ z.1 * z.1 := by exact_mod_cast hb
    have : |(z.2 : ℝ) * √2| ≤ |(z.1 : ℝ)| := by
      refine sq_le_sq.1 ?_
      nlinarith
    rw [abs_of_nonneg ha'] at this
    linarith [neg_abs_le ((z.2 : ℝ) * √2)]
  · have hb' : (0 : ℝ) ≤ z.2 := by exact_mod_cast hb
    have ha' : (z.1 : ℝ) * z.1 ≤ 2 * ((z.2 : ℝ) * z.2) := by exact_mod_cast ha
    have h3 : 0 ≤ (z.2 : ℝ) * √2 := by positivity
    have : |(z.1 : ℝ)| ≤ |(z.2 : ℝ) * √2| := by
      refine sq_le_sq.1 ?_
      nlinarith
    rw [abs_of_nonneg h3] at this
    linarith [neg_abs_le (z.1 : ℝ)]

/-! ### Normal forms of monomials -/

/-- The normal form of a product of two operators of one agent. `none` means zero. -/
def norm₁ (p q : ℕ) : Option (ℕ × ℕ) :=
  if p = q then some (p, 0) else if p = 0 then some (q, 0)
  else if p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2 then none else some (p, q)

/-- The number of a monomial. -/
def enc (p q r s : ℕ) : ℕ := p + 6 * (q + 6 * (r + 6 * s))

/-- The number of the normal form of `(A p * A q) ⊗ (B r * B s)`, or `none` if it is zero.
A monomial and its adjoint get the same number. -/
def key (p q r s : ℕ) : Option ℕ :=
  match norm₁ p q, norm₁ r s with
  | some (p, q), some (r, s) =>
    match norm₁ q p, norm₁ s r with
    | some (p', q'), some (r', s') => some (min (enc p q r s) (enc p' q' r' s'))
    | _, _ => none
  | _, _ => none

variable {φ : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- The value of the monomial with a given number. -/
def dec (φ : ℕ → ℕ → ℕ → ℕ → ℝ) (k : ℕ) : ℝ := φ (k % 6) (k / 6 % 6) (k / 36 % 6) (k / 216)

theorem dec_enc {p q r s : ℕ} (hp : p < 6) (hq : q < 6) (hr : r < 6) :
    dec φ (enc p q r s) = φ p q r s := by
  unfold dec enc
  congr 1 <;> omega

theorem norm₁_lt {p q p' q' : ℕ} (hp : p < 6) (hq : q < 6) (h : norm₁ p q = some (p', q')) :
    p' < 6 ∧ q' < 6 := by
  unfold norm₁ at h
  split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> omega

theorem Moments.norm_left (h : Moments φ) {p q : ℕ} (r s : ℕ) :
    φ p q r s = (norm₁ p q).elim 0 fun m => φ m.1 m.2 r s := by
  unfold norm₁
  split_ifs with h1 h2 h3
  · subst h1; exact h.idem₁ _ _ _
  · subst h2; exact h.one₁ _ _ _
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.orth₁ _ _
    · rw [h.symm]; exact h.orth₁ _ _
  · rfl

theorem Moments.norm_right (h : Moments φ) {r s : ℕ} (p q : ℕ) :
    φ p q r s = (norm₁ r s).elim 0 fun m => φ p q m.1 m.2 := by
  unfold norm₁
  split_ifs with h1 h2 h3
  · subst h1; exact h.idem₂ _ _ _
  · subst h2; exact h.one₂ _ _ _
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.orth₂ _ _
    · rw [h.symm]; exact h.orth₂ _ _
  · rfl

theorem Moments.key_eq (h : Moments φ) {p q r s : ℕ} (hp : p < 6) (hq : q < 6) (hr : r < 6)
    (hs : s < 6) : φ p q r s = (key p q r s).elim 0 (dec φ) := by
  rw [h.norm_left, key]
  rcases h1 : norm₁ p q with _ | ⟨p1, q1⟩
  · rfl
  obtain ⟨hp1, hq1⟩ := norm₁_lt hp hq h1
  simp only [Option.elim_some]
  rw [h.norm_right]
  rcases h2 : norm₁ r s with _ | ⟨r1, s1⟩
  · rfl
  obtain ⟨hr1, hs1⟩ := norm₁_lt hr hs h2
  simp only [Option.elim_some]
  have e : φ p1 q1 r1 s1 = (norm₁ q1 p1).elim 0 fun m => (norm₁ s1 r1).elim 0 fun m' =>
      φ m.1 m.2 m'.1 m'.2 := by
    rw [h.symm, h.norm_left]
    rcases norm₁ q1 p1 with _ | m
    · rfl
    · simp only [Option.elim_some]; exact h.norm_right _ _
  rcases h3 : norm₁ q1 p1 with _ | ⟨p2, q2⟩
  · rw [e, h3]; rfl
  rcases h4 : norm₁ s1 r1 with _ | ⟨r2, s2⟩
  · rw [e, h3, h4]; rfl
  obtain ⟨hp2, hq2⟩ := norm₁_lt hq1 hp1 h3
  obtain ⟨hr2, hs2⟩ := norm₁_lt hs1 hr1 h4
  rw [h3, h4] at e
  simp only [Option.elim_some] at e ⊢
  rcases min_choice (enc p1 q1 r1 s1) (enc p2 q2 r2 s2) with hm | hm <;> rw [hm]
  · exact (dec_enc hp1 hq1 hr1).symm
  · rw [dec_enc hp2 hq2 hr2]; exact e

/-! ### Linear combinations of monomials -/

/-- The value of a list of coefficients and monomials. -/
noncomputable def eval (φ : ℕ → ℕ → ℕ → ℕ → ℝ) (l : List (ℕ × ℤ × ℤ)) : ℝ :=
  (l.map fun e => val e.2 * dec φ e.1).sum

/-- Add a term to a combination. -/
def insert (k : ℕ) (z : ℤ × ℤ) : List (ℕ × ℤ × ℤ) → List (ℕ × ℤ × ℤ)
  | [] => [(k, z)]
  | e :: l => if e.1 = k then (k, add z e.2) :: l else e :: insert k z l

theorem eval_insert (k z) (l : List (ℕ × ℤ × ℤ)) :
    eval φ (insert k z l) = val z * dec φ k + eval φ l := by
  induction l with
  | nil => simp [insert, eval]
  | cons e l ih =>
    unfold insert
    split_ifs with h
    · subst h; simp only [eval, List.map_cons, List.sum_cons, val_add]; ring
    · simp only [eval, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

/-- Add all terms of `m` to `l`. -/
def insertAll (m l : List (ℕ × ℤ × ℤ)) : List (ℕ × ℤ × ℤ) :=
  m.foldr (fun e l => insert e.1 e.2 l) l

theorem eval_insertAll (m l : List (ℕ × ℤ × ℤ)) :
    eval φ (insertAll m l) = eval φ m + eval φ l := by
  induction m with
  | nil => simp [insertAll, eval]
  | cons e m ih =>
    have : insertAll (e :: m) l = insert e.1 e.2 (insertAll m l) := rfl
    rw [this, eval_insert, ih]; simp only [eval, List.map_cons, List.sum_cons]; ring

theorem eval_eq_zero {l : List (ℕ × ℤ × ℤ)}
    (h : (l.all fun e => decide (e.2.1 = 0) && decide (e.2.2 = 0)) = true) : eval φ l = 0 := by
  unfold eval
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  simp [val, this.1, this.2]

/-! ### Certificates -/

/-- One weighted square: a coefficient and the entries of a vector. -/
abbrev Square := (ℤ × ℤ) × List (ℤ × ℤ)

/-- The `i, j` entry of the Gram matrix `∑ d c cᵀ` of a list of squares. -/
def entry (S : List Square) (i j : ℕ) : ℤ × ℤ :=
  S.foldr (fun e z => add (mul e.1 (mul (e.2.getD i (0, 0)) (e.2.getD j (0, 0)))) z) (0, 0)

theorem val_entry (S : List Square) (i j : ℕ) : val (entry S i j) =
    (S.map fun e => val e.1 * (val (e.2.getD i (0, 0)) * val (e.2.getD j (0, 0)))).sum := by
  induction S with
  | nil => simp [entry, val]
  | cons e S ih =>
    have : entry (e :: S) i j =
      add (mul e.1 (mul (e.2.getD i (0, 0)) (e.2.getD j (0, 0)))) (entry S i j) := rfl
    rw [this, val_add, val_mul, val_mul, ih]; simp

/-- The terms of a sum of squares. The operators are `A (u i) ⊗ B (v i)`, with `(u i, v i)`
the `i`-th entry of `W`. -/
def terms (W : List (ℕ × ℕ)) (S : List Square) : List (ℕ × ℤ × ℤ) :=
  (List.range W.length).flatMap fun i => (List.range W.length).filterMap fun j =>
    (key (W.getD i (0, 0)).1 (W.getD j (0, 0)).1 (W.getD i (0, 0)).2 (W.getD j (0, 0)).2).map
      fun k => (k, entry S i j)

theorem sum_range_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]; simp

theorem eval_terms (h : Moments φ) {W : List (ℕ × ℕ)}
    (hW : (W.all fun w => decide (w.1 < 6) && decide (w.2 < 6)) = true) (S : List Square) :
    eval φ (terms W S) = ∑ i : Fin W.length, ∑ j : Fin W.length, val (entry S i j) *
      φ (W.getD i (0, 0)).1 (W.getD j (0, 0)).1 (W.getD i (0, 0)).2 (W.getD j (0, 0)).2 := by
  have hlt : ∀ i, (W.getD i (0, 0)).1 < 6 ∧ (W.getD i (0, 0)).2 < 6 := by
    intro i
    rcases lt_or_le i W.length with hi | hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have := List.all_eq_true.1 hW _ (List.getElem_mem hi)
      simpa using this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; simp
  unfold terms eval
  rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, sum_range_list]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Function.comp_apply, List.map_filterMap, ← sum_range_list W.length fun j =>
    val (entry S i j) * φ (W.getD i (0, 0)).1 (W.getD j (0, 0)).1 (W.getD i (0, 0)).2
      (W.getD j (0, 0)).2]
  generalize List.range W.length = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filterMap_cons,
      h.key_eq (hlt i).1 (hlt j).1 (hlt i).2 (hlt j).2]
    cases key (W.getD i (0, 0)).1 (W.getD j (0, 0)).1 (W.getD i (0, 0)).2 (W.getD j (0, 0)).2
    · simp
    · simp

theorem terms_nonneg (h : Moments φ) {W : List (ℕ × ℕ)}
    (hW : (W.all fun w => decide (w.1 < 6) && decide (w.2 < 6)) = true) {S : List Square}
    (hS : (S.all fun e => nonneg e.1) = true) : 0 ≤ eval φ (terms W S) := by
  rw [eval_terms h hW]
  simp only [val_entry]
  induction S with
  | nil => simp
  | cons e S ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hS
    have h1 := ih hS.2
    have h2 := mul_nonneg (val_nonneg hS.1) (h.pos W.length (fun i => (W.getD i (0, 0)).1)
      (fun i => (W.getD i (0, 0)).2) fun i => val (e.2.getD i (0, 0)))
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    refine add_nonneg (le_of_le_of_eq h2 ?_) h1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

/-- The check: `S` is a list of squares with nonnegative coefficients, and the sum of these
squares equals `target`. -/
def check (W : List (ℕ × ℕ)) (S : List Square) (target : List (ℕ × ℤ × ℤ)) : Bool :=
  (W.all fun w => decide (w.1 < 6) && decide (w.2 < 6)) && (S.all fun e => nonneg e.1) &&
    (insertAll (terms W S) (target.map fun e => (e.1, -e.2.1, -e.2.2))).all
      fun e => decide (e.2.1 = 0) && decide (e.2.2 = 0)

/-- **Soundness of the checker.** -/
theorem nonneg_of_check (h : Moments φ) {W S target} (hc : check W S target = true) :
    0 ≤ eval φ target := by
  unfold check at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  have h0 := eval_eq_zero (φ := φ) hc.2
  have hn : eval φ (target.map fun e => (e.1, -e.2.1, -e.2.2)) = -eval φ target := by
    generalize target = l
    induction l with
    | nil => simp [eval]
    | cons e l ih =>
      simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; simp only [val]; push_cast; ring
  rw [eval_insertAll, hn] at h0
  linarith [terms_nonneg h hc.1.1 hc.1.2]

end Rendezvous.Sos
