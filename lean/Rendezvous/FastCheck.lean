import Rendezvous.CaseData

/-!
# A fast check of the certificates from marginals

This file imports nothing from mathlib, so that the kernel can evaluate the program quickly.
`CaseCheck.lean` proves that the program is right.
-/

namespace Rendezvous.Fano

/-- The entry for the function with number `i`. -/
def entryAt (table : List Nat) (i : Nat) : Nat := table.getD (i / 81) 0 / 2 ^ (22 * (i % 81)) % 2 ^ 22

/-! The same quantities as in `ByMarginals`, computed with natural numbers only. The tables
`dest` and `others` are packed into numbers in base 8. -/

/-- Entry `3 z + k` of a packed table. -/
def look (T z k : Nat) : Nat := T / 8 ^ (3 * z + k) % 8

/-- The table `dest`. -/
def destCode : Nat := 0x446b5a3b06a720c8

/-- The first components of `others`. -/
def fstCode : Nat := 0x3210258501615111

/-- The second components of `others`. -/
def sndCode : Nat := 0x4a9ccb5b8cba6773

/-- The value of `F` at `n`. The kernel evaluates `n` before it unfolds `F`. -/
def force {α : Type} (n : Nat) (F : Nat → α) : α :=
  match n with
  | 0 => F 0
  | k + 1 => F (k + 1)

theorem force_eq {α : Type} (n : Nat) (F : Nat → α) : force n F = F n := by
  cases n <;> rfl

/-- The value of `F` at a triple whose entries are evaluated first. -/
def force₃ {α : Type} (t : Nat × Nat × Nat) (F : Nat × Nat × Nat → α) : α :=
  force t.1 fun x => force t.2.1 fun y => force t.2.2 fun z => F (x, y, z)

theorem force₃_eq {α : Type} (t : Nat × Nat × Nat) (F : Nat × Nat × Nat → α) :
    force₃ t F = F t := by
  simp only [force₃, force_eq]

/-- A list with all entries evaluated. -/
def forceList {α : Type} : List (Nat × Nat × Nat) → (List (Nat × Nat × Nat) → α) → α
  | [], F => F []
  | t :: l, F => force₃ t fun t => forceList l fun l => F (t :: l)

theorem forceList_eq {α : Type} (l : List (Nat × Nat × Nat))
    (F : List (Nat × Nat × Nat) → α) : forceList l F = F l := by
  induction l generalizing F with
  | nil => rfl
  | cons t l ih => simp only [forceList, force₃_eq, ih]

/-- The start of agent 1 or 2, the destination, and the weight times `s z`, or `6 - s z`. -/
def share (W i n z : Nat) (first : Bool) : Nat × Nat × Nat :=
  let k := i / 3 ^ z % 3
  let a := look destCode z k
  bif first then (look fstCode z k, a, W / 8 ^ a % 8 * (n / 8 ^ z % 8))
  else (look sndCode z k, a, W / 8 ^ a % 8 * (6 - n / 8 ^ z % 8))

/-- All fourteen shares. -/
def shares (W i n : Nat) : List (Nat × Nat × Nat) :=
  [share W i n 0 true, share W i n 0 false, share W i n 1 true, share W i n 1 false,
    share W i n 2 true, share W i n 2 false, share W i n 3 true, share W i n 3 false,
    share W i n 4 true, share W i n 4 false, share W i n 5 true, share W i n 5 false,
    share W i n 6 true, share W i n 6 false]

/-- The sum of the shares for the start `x` and the destination `a`. -/
def loadN (x a : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (y, b, u) :: l => bif Nat.beq x y && Nat.beq a b then u + loadN x a l else loadN x a l

/-- The shares of the start `x`. -/
def pick {α : Type} (x : Nat) : List (Nat × Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], F => F []
  | (y, b, u) :: l, F => bif Nat.beq x y then pick x l fun r => F ((b, u) :: r) else pick x l F

/-- The sum of the shares for the destination `a` in a list that `pick` returns. -/
def loadR (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (b, u) :: l => bif Nat.beq a b then u + loadR a l else loadR a l

/-- The largest of `m` and the loads at the destinations in the second list. -/
def capR (r : List (Nat × Nat)) : List (Nat × Nat) → Nat → Nat
  | [], m => m
  | (b, _) :: l, m => force (loadR b r) fun v => bif Nat.ble v m then capR r l m else capR r l v

/-- The largest load at `x`. -/
def capN (l : List (Nat × Nat × Nat)) (x : Nat) : Nat := pick x l fun r => capR r r 0

theorem pick_eq {α : Type} (x : Nat) (l : List (Nat × Nat × Nat)) (F : List (Nat × Nat) → α) :
    pick x l F = F (pick x l fun r => r) := by
  induction l generalizing α F with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨y, b, u⟩ := t
    unfold pick
    cases Nat.beq x y
    · exact ih F
    · simp only [cond_true]
      rw [ih fun r => F ((b, u) :: r), ih fun r => (b, u) :: r]

theorem loadN_eq (x a : Nat) (l : List (Nat × Nat × Nat)) :
    loadN x a l = loadR a (pick x l fun r => r) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨y, b, u⟩ := t
    unfold loadN pick
    cases Nat.beq x y
    · simpa using ih
    · simp only [cond_true, Bool.true_and]
      rw [pick_eq x l fun r => (b, u) :: r, loadR, ih]

theorem le_capR (r l : List (Nat × Nat)) (m : Nat) :
    m ≤ capR r l m ∧ ∀ e ∈ l, loadR e.1 r ≤ capR r l m := by
  induction l generalizing m with
  | nil => exact ⟨Nat.le_refl _, fun e he => nomatch he⟩
  | cons t l ih =>
    obtain ⟨b, u⟩ := t
    unfold capR
    rw [force_eq]
    cases h : Nat.ble (loadR b r) m
    · have h' : m ≤ loadR b r := by
        rcases Nat.le_total m (loadR b r) with h1 | h1
        · exact h1
        · rw [Nat.ble_eq_true_of_le h1] at h; cases h
      obtain ⟨h1, h2⟩ := ih (loadR b r)
      refine ⟨Nat.le_trans h' h1, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact h1
      · exact h2 e he
    · have h' := Nat.le_of_ble_eq_true h
      obtain ⟨h1, h2⟩ := ih m
      refine ⟨h1, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.le_trans h' h1
      · exact h2 e he

theorem loadR_eq_zero (a : Nat) (r : List (Nat × Nat)) (h : ∀ e ∈ r, a ≠ e.1) :
    loadR a r = 0 := by
  induction r with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨b, u⟩ := t
    unfold loadR
    have : Nat.beq a b = false := by
      cases hb : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) (h (b, u) (List.mem_cons_self ..))
    rw [this]
    exact ih fun e he => h e (List.mem_cons_of_mem _ he)

theorem loadN_le_capN (x a : Nat) (l : List (Nat × Nat × Nat)) : loadN x a l ≤ capN l x := by
  rw [loadN_eq, capN, pick_eq x l fun r => capR r r 0]
  generalize (pick x l fun r => r) = r
  by_cases h : ∃ e ∈ r, a = e.1
  · obtain ⟨e, he, rfl⟩ := h
    exact (le_capR r r 0).2 e he
  · rw [loadR_eq_zero a r fun e he hae => h ⟨e, he, hae⟩]; exact Nat.zero_le _

/-- The check of a certificate from marginals. `W` contains the weights in base 8. -/
def fastCheck (W B i n : Nat) : Bool :=
  Nat.ble (n / 8 ^ 0 % 8) 6 && Nat.ble (n / 8 ^ 1 % 8) 6 && Nat.ble (n / 8 ^ 2 % 8) 6 &&
  Nat.ble (n / 8 ^ 3 % 8) 6 && Nat.ble (n / 8 ^ 4 % 8) 6 && Nat.ble (n / 8 ^ 5 % 8) 6 &&
  Nat.ble (n / 8 ^ 6 % 8) 6 &&
  forceList (shares W i n) fun l => Nat.ble
    (2 * (capN l 0 + capN l 1 + capN l 2 + capN l 3 + capN l 4 + capN l 5 + capN l 6)) (6 * B)

/-- The weights in base 8. -/
def biasCode : Nat := 0x11092

/-- Seven weights 1 in base 8. -/
def oneCode : Nat := 0x49249

/-- The check for the function with number `i`. Entries that refer to a configuration are
checked in `CaseCheck.lean`. -/
def marginalCheck (W B : Nat) (table : List Nat) (i : Nat) : Bool :=
  force i fun i => force (entryAt table i) fun n => Nat.ble (8 ^ 7) n || fastCheck W B i n

theorem uniform_marginals :
    (List.range 2187).all (marginalCheck oneCode 7 uniformTable) = true := by decide +kernel

theorem biased_marginals :
    (List.range 2187).all (marginalCheck biasCode 12 biasedTable) = true := by decide +kernel

end Rendezvous.Fano
