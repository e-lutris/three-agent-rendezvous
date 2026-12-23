import Rendezvous.Cases
import Rendezvous.FastCheck

/-!
# All functions of agent 3 are covered

The kernel checks the certificates in `CaseData.lean`. The result is a bound for every
function `g` of agent 3.
-/

open Finset
open scoped BigOperators

namespace Rendezvous.Fano

/-- The function of agent 3 with number `i`. -/
def move (i : ℕ) (z : Fin 7) : Fin 3 := ⟨i / 3 ^ z.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Digit `i` of `n` in base 8, as an element of `Fin 7`. -/
def digit (n i : ℕ) : Fin 7 := ⟨n / 8 ^ i % 8 % 7, Nat.mod_lt _ (by norm_num)⟩

/-- The configuration with a given number. -/
def config (n : ℕ) : Config :=
  ⟨digit n 0, digit n 1, digit n 2, digit n 3, digit n 4, digit n 5, digit n 6, digit n 7,
    digit n 8, digit n 9, digit n 10, digit n 11, digit n 12, digit n 13⟩

/-- The places of the terms in the configuration with a given number. -/
def places (n : ℕ) (z : Fin 7) : Fin 8 := ⟨n / 8 ^ (14 + z.val) % 8, Nat.mod_lt _ (by norm_num)⟩

instance (w t g C f) : Decidable (ByConfig w t g C f) := by unfold ByConfig; infer_instance

/-! ### The fast check is correct -/

theorem look_dest : ∀ (z : Fin 7) (k : Fin 3), look destCode z k = dest z k := by decide
theorem look_fst : ∀ (z : Fin 7) (k : Fin 3), look fstCode z k = (others z k).1 := by decide
theorem look_snd : ∀ (z : Fin 7) (k : Fin 3), look sndCode z k = (others z k).2 := by decide

theorem beq_fin : ∀ a b : Fin 7, Nat.beq a b = decide (a = b) := by decide

theorem loadN_shares {w : Fin 7 → ℕ} {W : ℕ} (hW : ∀ a : Fin 7, W / 8 ^ a.val % 8 = w a)
    (i n : ℕ) (x a : Fin 7) :
    loadN x a (shares W i n) = load w (move i) (fun z => n / 8 ^ z.val % 8) x a := by
  have key : ∀ (z : Fin 7) (l : List (ℕ × ℕ × ℕ)),
      loadN x a (share W i n z true :: share W i n z false :: l) =
      (if dest z (move i z) = a then w a * (if (others z (move i z)).1 = x then n / 8 ^ z.val % 8
        else if (others z (move i z)).2 = x then 6 - n / 8 ^ z.val % 8 else 0) else 0) +
        loadN x a l := by
    intro z l
    have h1 := look_dest z (move i z)
    have h2 := look_fst z (move i z)
    have h3 := look_snd z (move i z)
    have hk : ((move i z : Fin 3) : ℕ) = i / 3 ^ z.val % 3 := rfl
    rw [hk] at h1 h2 h3
    have hne := others_ne z (move i z)
    simp only [share, loadN, cond_true, cond_false, h1, h2, h3, hW, beq_fin]
    by_cases ha : dest z (move i z) = a
    · by_cases hx : (others z (move i z)).1 = x
      · have hx2 : (others z (move i z)).2 ≠ x := fun h => hne (hx.trans h.symm)
        simp [ha, hx, hx2, eq_comm (a := x)]
      · by_cases hy : (others z (move i z)).2 = x <;>
          simp [ha, hx, hy, eq_comm (a := x)]
    · simp [ha, eq_comm (a := a)]
  unfold load
  rw [Fin.sum_univ_seven]
  have e : shares W i n = [
      share W i n (0 : Fin 7) true, share W i n (0 : Fin 7) false, share W i n (1 : Fin
      7) true, share W i n (1 : Fin 7) false, share W i n (2 : Fin 7) true, share W i n
      (2 : Fin 7) false, share W i n (3 : Fin 7) true, share W i n (3 : Fin 7) false,
      share W i n (4 : Fin 7) true, share W i n (4 : Fin 7) false, share W i n (5 : Fin
      7) true, share W i n (5 : Fin 7) false, share W i n (6 : Fin 7) true, share W i n
      (6 : Fin 7) false] := rfl
  rw [e, key 0, key 1, key 2, key 3, key 4, key 5, key 6]
  simp only [loadN, add_assoc, add_zero]

theorem byMarginals_of_fastCheck {w : Fin 7 → ℕ} {W B i n : ℕ}
    (hW : ∀ a : Fin 7, W / 8 ^ a.val % 8 = w a) (h : fastCheck W B i n = true) :
    ByMarginals w (move i) (fun z => n / 8 ^ z.val % 8) B := by
  unfold fastCheck at h
  rw [forceList_eq] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, hB⟩ := h
  refine ⟨fun z => ?_, fun x => capN (shares W i n) x, fun x a => ?_, ?_⟩
  · fin_cases z <;> assumption
  · rw [← loadN_shares hW]; exact loadN_le_capN _ _ _
  · rw [Fin.sum_univ_seven]; exact hB

/-- The weights of the biased starts: 4 has weight 1, and 0, 1, 2, 5 have weight 2. -/
def bias : Fin 7 → ℕ := ![2, 2, 2, 0, 1, 2, 0]

theorem biasCode_spec : ∀ a : Fin 7, biasCode / 8 ^ a.val % 8 = bias a := by decide
theorem oneCode_spec : ∀ a : Fin 7, oneCode / 8 ^ a.val % 8 = (fun _ => 1 : Fin 7 → ℕ) a := by
  decide

theorem exists_move (g : Fin 7 → Fin 3) : ∃ i < 2187, g = move i := by
  have h0 := (g 0).isLt; have h1 := (g 1).isLt; have h2 := (g 2).isLt; have h3 := (g 3).isLt
  have h4 := (g 4).isLt; have h5 := (g 5).isLt; have h6 := (g 6).isLt
  refine ⟨(g 0).val + 3 * (g 1).val + 9 * (g 2).val + 27 * (g 3).val + 81 * (g 4).val +
    243 * (g 5).val + 729 * (g 6).val, by omega, ?_⟩
  funext z
  apply Fin.ext
  fin_cases z
  · change (g 0).val = _ / 1 % 3; omega
  · change (g 1).val = _ / 3 % 3; omega
  · change (g 2).val = _ / 9 % 3; omega
  · change (g 3).val = _ / 27 % 3; omega
  · change (g 4).val = _ / 81 % 3; omega
  · change (g 5).val = _ / 243 % 3; omega
  · change (g 6).val = _ / 729 % 3; omega

/-- The check of the entries that refer to a configuration. -/
def configCheck (w : Fin 7 → ℕ) (t : ℕ) (table configs : List ℕ) (i : ℕ) : Bool :=
  Nat.blt (entryAt table i) (8 ^ 7) ||
    let c := configs.getD (entryAt table i - 8 ^ 7) 0
    decide (ByConfig w t (move i) (config c) (places c))

theorem cases_of_checks {w : Fin 7 → ℕ} {W t B : ℕ} {table configs : List ℕ}
    (hW : ∀ a : Fin 7, W / 8 ^ a.val % 8 = w a) {n : ℕ} (hn : 2187 ≤ n)
    (h : (List.range n).all (marginalCheck W B table) = true)
    (h' : (List.range n).all (configCheck w t table configs) = true) (g : Fin 7 → Fin 3) :
    (∃ s, ByMarginals w g s B) ∨ ∃ C f, ByConfig w t g C f := by
  obtain ⟨i, hi, rfl⟩ := exists_move g
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 (hi.trans_le hn))
  have h2 := List.all_eq_true.1 h' i (List.mem_range.2 (hi.trans_le hn))
  unfold marginalCheck at h1
  rw [force_eq, force_eq] at h1
  unfold configCheck at h2
  generalize entryAt table i = m at h1 h2
  rw [Bool.or_eq_true, Nat.ble_eq] at h1
  rw [Bool.or_eq_true, Nat.blt_eq] at h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd h2 (not_lt.2 h1)
    · exact .inr ⟨_, _, of_decide_eq_true h2⟩
  · exact .inl ⟨_, byMarginals_of_fastCheck hW h1⟩

theorem uniform_configs : (List.range 2187).all
    (configCheck (fun _ => 1) 1 uniformTable uniformConfigs) = true := by decide +kernel

theorem biased_configs : (List.range 2187).all
    (configCheck bias 2 biasedTable biasedConfigs) = true := by decide +kernel

variable {p : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ}

/-- The bound for uniformly random starts and a deterministic agent 3. -/
theorem uniform_le (hc : Correlation p) (g : Fin 7 → Fin 3) :
    ∑ z, term (fun _ => 1) p z (g z) ≤ (38 + 8 * √2) / 7 := by
  rcases cases_of_checks oneCode_spec le_rfl uniform_marginals uniform_configs g with ⟨s, h⟩ | ⟨C, f, h⟩
  · obtain ⟨α, β, hp, -⟩ := hc.exists_moments
    refine (h.bound hp).trans ?_
    have h2 : 7 / 5 ≤ √2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
    push_cast; linarith
  · exact h.uniform hc

/-- The bound for the biased starts and a deterministic agent 3. -/
theorem biased_le (hc : Correlation p) (g : Fin 7 → Fin 3) :
    ∑ z, term bias p z (g z) ≤ 88 / 7 := by
  rcases cases_of_checks biasCode_spec le_rfl biased_marginals biased_configs g with ⟨s, h⟩ | ⟨C, f, h⟩
  · obtain ⟨α, β, hp, -⟩ := hc.exists_moments
    refine (h.bound hp).trans ?_
    norm_num
  · exact h.biased hc

end Rendezvous.Fano
