import Rendezvous.Classical
import Rendezvous.Search
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# The map with seven vertices and its classical optimum (Theorem 1(a))

The proof follows the counting of the paper up to the point where the score is a sum of seven
permanents. The case analysis is replaced by the finite search in `Search.lean`.
-/

open Finset
open scoped BigOperators

namespace Rendezvous

/-- The map with seven vertices: `i` and `j` are adjacent when `i + j` is 0, 1 or 3
modulo 7. The case `i = j` is included, so 0, 4 and 5 carry loops. -/
def M7 : RMap (Fin 7) where
  N i := {j | (i.val + j.val) % 7 = 0 ∨ (i.val + j.val) % 7 = 1 ∨ (i.val + j.val) % 7 = 3}
  symm := by decide
  nonempty := by decide

namespace Fano
open Search

/-- The three destinations of a start, in increasing order. -/
def dest : Fin 7 → Fin 3 → Fin 7 :=
  ![![0, 1, 3], ![0, 2, 6], ![1, 5, 6], ![0, 4, 5], ![3, 4, 6], ![2, 3, 5], ![1, 2, 4]]

/-- The place of the destination `a` in the list of its `k`-th start `dest a k`. -/
def place : Fin 7 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![2, 0, 1], ![1, 1, 2], ![1, 2, 2], ![2, 2, 2]]

theorem mem_N (i j : Fin 7) : j ∈ M7.N i ↔ ∃ k, dest i k = j := by revert i j; decide

theorem dest_place (a : Fin 7) (k : Fin 3) (l : Fin 3) :
    dest (dest a k) l = a ↔ l = place a k := by revert a k l; decide

theorem dest_injective (a : Fin 7) : Function.Injective (dest a) := by revert a; decide

/-- The number of agents, as an element of `Cnt`. -/
def cnt (b : Fin 3 → Bool) : Cnt :=
  match b 0, b 1, b 2 with
  | false, false, false => .z
  | true, false, false => .o
  | false, true, false => .o
  | false, false, true => .o
  | true, true, false => .t
  | true, false, true => .t
  | false, true, true => .t
  | true, true, true => .h

/-- A permanent is at most `gain` of its column sums. -/
theorem perm_le : ∀ b : Fin 3 → Fin 3 → Bool,
    (∑ σ : Equiv.Perm (Fin 3), if ∀ i, b i (σ i) = true then 1 else 0) ≤
      gain (cnt fun i => b i 0) (cnt fun i => b i 1) (cnt fun i => b i 2) := by
  decide +kernel

/-- The count at destination number `k`. -/
def _root_.Rendezvous.Search.Split.p (s : Split) : Fin 3 → Cnt := ![s.p1, s.p2, s.p3]

/-- The choices of three agents at one start form a split. -/
theorem exists_split : ∀ c : Fin 3 → Fin 3, ∃ s : Split, ∀ k, s.p k = cnt fun i => c i = k := by
  have : ∀ u v w : Fin 3, ∃ s : Split, ∀ k, s.p k = cnt fun i => (![u, v, w] : Fin 3 → Fin 3) i = k := by
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      first
      | exact ⟨.s300, by decide⟩ | exact ⟨.s210, by decide⟩ | exact ⟨.s201, by decide⟩
      | exact ⟨.s120, by decide⟩ | exact ⟨.s111, by decide⟩ | exact ⟨.s102, by decide⟩
      | exact ⟨.s030, by decide⟩ | exact ⟨.s021, by decide⟩ | exact ⟨.s012, by decide⟩
      | exact ⟨.s003, by decide⟩
  intro c
  obtain ⟨s, hs⟩ := this (c 0) (c 1) (c 2)
  refine ⟨s, fun k => (hs k).trans ?_⟩
  congr 1; funext i; fin_cases i <;> rfl

/-- The wins at `a` are counted by permutations of the three starts of `a`. -/
theorem wins_eq (f : Fin 3 → Fin 7 → Fin 7) (hf : ∀ i x, f i x ∈ M7.N x) (a : Fin 7) :
    (∑ x : Fin 3 → Fin 7 with Function.Injective x,
        if (fun i => f i (x i)) = fun _ => a then 1 else 0) =
      ∑ σ : Equiv.Perm (Fin 3), if ∀ i, f i (dest a (σ i)) = a then 1 else 0 := by
  have hinj : Function.Injective fun σ : Equiv.Perm (Fin 3) => fun i => dest a (σ i) := by
    intro σ τ h
    ext i
    have := dest_injective a (congrFun h i)
    rw [this]
  have e : (∑ σ : Equiv.Perm (Fin 3), if ∀ i, f i (dest a (σ i)) = a then 1 else 0) =
      ∑ x ∈ univ.image (fun σ : Equiv.Perm (Fin 3) => fun i => dest a (σ i)),
        if (fun i => f i (x i)) = fun _ => a then 1 else 0 := by
    rw [sum_image fun σ _ τ _ h => hinj h]
    exact sum_congr rfl fun σ _ => by simp only [funext_iff]
  rw [e]
  symm
  refine sum_subset (fun x hx => ?_) fun x hx hx' => ?_
  · obtain ⟨σ, -, rfl⟩ := mem_image.1 hx
    exact mem_filter.2 ⟨mem_univ _, (dest_injective a).comp σ.injective⟩
  · rw [if_neg]
    intro h
    have hxi := (mem_filter.1 hx).2
    have h1 : ∀ i, ∃ k, dest a k = x i := fun i => by
      have := hf i (x i)
      rw [congrFun h i] at this
      exact (mem_N _ _).1 (M7.symm _ _ this)
    choose k hk using h1
    have hk' : Function.Injective k := fun i j hij => hxi (by rw [← hk, ← hk, hij])
    refine hx' (mem_image.2 ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.1 hk'),
      mem_univ _, ?_⟩)
    funext i; exact hk i

theorem detScore_le (f : Fin 3 → Fin 7 → Fin 7) (hf : ∀ i x, f i x ∈ M7.N x) :
    detScore .distinct f ≤ 7 := by
  -- `c i x` is the number of the destination that agent `i` chooses at `x`
  choose c hc using fun i x => (mem_N x (f i x)).1 (hf i x)
  choose s hs using fun x => exists_split fun i => c i x
  have hb : ∀ i a k, f i (dest a k) = a ↔ c i (dest a k) = place a k := fun i a k => by
    rw [← hc i (dest a k)]; exact dest_place a k _
  have key : ∀ a, (∑ x : Fin 3 → Fin 7 with Function.Injective x,
        if (fun i => f i (x i)) = fun _ => a then 1 else 0) ≤
      gain ((s (dest a 0)).p (place a 0)) ((s (dest a 1)).p (place a 1))
        ((s (dest a 2)).p (place a 2)) := by
    intro a
    rw [wins_eq f hf a]
    have := perm_le fun i k => decide (c i (dest a k) = place a k)
    simp only [decide_eq_true_eq] at this
    rw [hs, hs, hs]
    simpa only [hb] using this
  have h7 : detScore .distinct f = ∑ a, ∑ x : Fin 3 → Fin 7 with Function.Injective x,
      if (fun i => f i (x i)) = fun _ => a then 1 else 0 := by
    unfold detScore
    rw [sum_comm]
    rfl
  rw [h7]
  refine (sum_le_sum fun a _ => key a).trans ?_
  refine le_trans (le_of_eq ?_) (split_bound (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6))
  rw [Fin.sum_univ_seven]
  rfl

/-- The deterministic strategy of the paper with score 7. -/
def best : Fin 3 → Fin 7 → Fin 7 :=
  ![![1, 2, 5, 0, 4, 5, 4], ![0, 0, 5, 4, 4, 5, 2], ![0, 0, 1, 5, 4, 2, 4]]

theorem best_legal : ∀ i x, best i x ∈ M7.N x := by decide

theorem best_score : detScore .distinct best = 7 := by decide +kernel

end Fano

/-- **Theorem 1(a).** -/
theorem classical_optimum : IsGreatest
    {s : ℝ | ∃ P : Behaviour 3 (Fin 7) (Fin 7), IsClassical M7.N .distinct P ∧
      s = score .distinct P} 7 := by
  constructor
  · refine ⟨det Fano.best, isClassical_det _ Fano.best_legal, ?_⟩
    rw [score_det, Fano.best_score]; norm_num
  · rintro s ⟨P, hP, rfl⟩
    exact_mod_cast score_le_of_det Fano.detScore_le hP

end Rendezvous
