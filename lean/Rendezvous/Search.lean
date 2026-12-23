/-!
# A finite search used for the classical optimum

Each of the seven starts distributes the choices of the three agents among its
three destinations. `Split` lists the ten ways to do this. `gain a b c` bounds
the permanent of a 3 x 3 matrix with entries 0 and 1 and column sums `a, b, c`.
The theorem `split_bound` says that the seven gains add up to at most 7.

The proof is a branch and bound over the starts 0, ..., 6. The bounds `B2`, `B1`
and `B0` replace a gain whose last columns are not known yet. The search is
evaluated by the Lean kernel. No compiled code is trusted.

This file needs only core Lean.
-/

namespace Rendezvous.Search

/-- The number of agents, from 0 to 3, that move from a given start to a given destination. -/
inductive Cnt | z | o | t | h
  deriving DecidableEq

/-- The value of a count as a natural number. -/
def Cnt.val : Cnt → Nat
  | .z => 0 | .o => 1 | .t => 2 | .h => 3

/-- The ways in which three agents can be distributed among three destinations. -/
inductive Split
  | s003 | s012 | s021 | s030 | s102 | s111 | s120 | s201 | s210 | s300

/-- The count at destination number 1. -/
def Split.p1 : Split → Cnt
  | .s003 | .s012 | .s021 | .s030 => .z
  | .s102 | .s111 | .s120 => .o
  | .s201 | .s210 => .t
  | .s300 => .h

/-- The count at destination number 2. -/
def Split.p2 : Split → Cnt
  | .s003 | .s102 | .s201 | .s300 => .z
  | .s012 | .s111 | .s210 => .o
  | .s021 | .s120 => .t
  | .s030 => .h

/-- The count at destination number 3. -/
def Split.p3 : Split → Cnt
  | .s030 | .s120 | .s210 | .s300 => .z
  | .s021 | .s111 | .s201 => .o
  | .s012 | .s102 => .t
  | .s003 => .h

/-- The largest permanent of a 3 x 3 matrix with entries 0 and 1 and the given column sums. -/
def gain : Cnt → Cnt → Cnt → Nat
  | .o, .o, .o => 1
  | .o, .o, .t => 1
  | .o, .o, .h => 1
  | .o, .t, .o => 1
  | .o, .t, .t => 2
  | .o, .t, .h => 2
  | .o, .h, .o => 1
  | .o, .h, .t => 2
  | .o, .h, .h => 2
  | .t, .o, .o => 1
  | .t, .o, .t => 2
  | .t, .o, .h => 2
  | .t, .t, .o => 2
  | .t, .t, .t => 2
  | .t, .t, .h => 3
  | .t, .h, .o => 2
  | .t, .h, .t => 3
  | .t, .h, .h => 4
  | .h, .o, .o => 1
  | .h, .o, .t => 2
  | .h, .o, .h => 2
  | .h, .t, .o => 2
  | .h, .t, .t => 3
  | .h, .t, .h => 4
  | .h, .h, .o => 2
  | .h, .h, .t => 4
  | .h, .h, .h => 6
  | _, _, _ => 0

/-- The weight used to charge an unknown column. -/
def mu : Cnt → Nat
  | .z => 10 | .o => 7 | .t => 3 | .h => 0

/-- Bound for a destination with two known columns. -/
def B2 : Cnt → Cnt → Nat
  | .z, .z => 10 | .z, .o => 10 | .z, .t => 10 | .z, .h => 10
  | .o, .z => 10 | .o, .o => 13 | .o, .t => 15 | .o, .h => 15
  | .t, .z => 10 | .t, .o => 15 | .t, .t => 19 | .t, .h => 24
  | .h, .z => 10 | .h, .o => 15 | .h, .t => 24 | .h, .h => 36

/-- Bound for a destination with one known column. -/
def B1 : Cnt → Nat
  | .z => 20 | .o => 20 | .t => 24 | .h => 36

/-- Bound for a destination without known columns. -/
def B0 : Nat := 36

theorem le_B2 : ∀ a b c, 6 * gain a b c + mu c ≤ B2 a b := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide

theorem le_B1 : ∀ a b, B2 a b + mu b ≤ B1 a := by
  intro a b; cases a <;> cases b <;> decide

theorem le_B0 : ∀ a, B1 a + mu a ≤ B0 := by
  intro a; cases a <;> decide

/-- Every split carries at least 20 units of weight. -/
theorem mu_split : ∀ s : Split, 20 ≤ mu s.p1 + mu s.p2 + mu s.p3 := by
  intro s; cases s <;> decide

/-- Does the test hold for all ten splits? -/
@[inline] def every (p : Split → Bool) : Bool :=
  p .s003 && p .s012 && p .s021 && p .s030 && p .s102 && p .s111 && p .s120 && p .s201 && p .s210 && p .s300

theorem every_spec {p : Split → Bool} (h : every p = true) (s : Split) : p s = true := by
  simp only [every, Bool.and_eq_true] at h
  cases s <;> simp only [h]

/-- After 7 starts: the bound is already below 8, or every continuation passes. -/
def test7 (s0 s1 s2 s3 s4 s5 s6 : Split) : Bool :=
  Nat.blt (6 * gain s0.p1 s1.p1 s3.p1 + 6 * gain s0.p2 s2.p1 s6.p1 + 6 * gain s1.p2 s5.p1 s6.p2 + 6 * gain s0.p3 s4.p1 s5.p2 + 6 * gain s3.p2 s4.p2 s6.p3 + 6 * gain s2.p2 s3.p3 s5.p3 + 6 * gain s1.p3 s2.p3 s4.p3) 48

/-- After 6 starts: the bound is already below 8, or every continuation passes. -/
def test6 (s0 s1 s2 s3 s4 s5 : Split) : Bool :=
  Nat.blt (6 * gain s0.p1 s1.p1 s3.p1 + B2 s0.p2 s2.p1 + B2 s1.p2 s5.p1 + 6 * gain s0.p3 s4.p1 s5.p2 + B2 s3.p2 s4.p2 + 6 * gain s2.p2 s3.p3 s5.p3 + 6 * gain s1.p3 s2.p3 s4.p3) 68 ||
    every fun s6 => test7 s0 s1 s2 s3 s4 s5 s6

/-- After 5 starts: the bound is already below 8, or every continuation passes. -/
def test5 (s0 s1 s2 s3 s4 : Split) : Bool :=
  Nat.blt (6 * gain s0.p1 s1.p1 s3.p1 + B2 s0.p2 s2.p1 + B1 s1.p2 + B2 s0.p3 s4.p1 + B2 s3.p2 s4.p2 + B2 s2.p2 s3.p3 + 6 * gain s1.p3 s2.p3 s4.p3) 88 ||
    every fun s5 => test6 s0 s1 s2 s3 s4 s5

/-- After 4 starts: the bound is already below 8, or every continuation passes. -/
def test4 (s0 s1 s2 s3 : Split) : Bool :=
  Nat.blt (6 * gain s0.p1 s1.p1 s3.p1 + B2 s0.p2 s2.p1 + B1 s1.p2 + B1 s0.p3 + B1 s3.p2 + B2 s2.p2 s3.p3 + B2 s1.p3 s2.p3) 108 ||
    every fun s4 => test5 s0 s1 s2 s3 s4

/-- After 3 starts: the bound is already below 8, or every continuation passes. -/
def test3 (s0 s1 s2 : Split) : Bool :=
  Nat.blt (B2 s0.p1 s1.p1 + B2 s0.p2 s2.p1 + B1 s1.p2 + B1 s0.p3 + B0 + B1 s2.p2 + B2 s1.p3 s2.p3) 128 ||
    every fun s3 => test4 s0 s1 s2 s3

/-- After 2 starts: the bound is already below 8, or every continuation passes. -/
def test2 (s0 s1 : Split) : Bool :=
  Nat.blt (B2 s0.p1 s1.p1 + B1 s0.p2 + B1 s1.p2 + B1 s0.p3 + B0 + B0 + B1 s1.p3) 148 ||
    every fun s2 => test3 s0 s1 s2

/-- After 1 start: the bound is already below 8, or every continuation passes. -/
def test1 (s0 : Split) : Bool :=
  Nat.blt (B1 s0.p1 + B1 s0.p2 + B0 + B1 s0.p3 + B0 + B0 + B0) 168 ||
    every fun s1 => test2 s0 s1

set_option maxRecDepth 100000 in
/-- The search succeeds. This is the only heavy computation. -/
theorem search : every test1 = true := by decide +kernel

/-- The seven gains add up to at most 7. -/
theorem split_bound (s0 s1 s2 s3 s4 s5 s6 : Split) :
    gain s0.p1 s1.p1 s3.p1 + gain s0.p2 s2.p1 s6.p1 + gain s1.p2 s5.p1 s6.p2 + gain s0.p3 s4.p1 s5.p2 + gain s3.p2 s4.p2 s6.p3 + gain s2.p2 s3.p3 s5.p3 + gain s1.p3 s2.p3 s4.p3 ≤ 7 := by
  have m0 := mu_split s0
  have m1 := mu_split s1
  have m2 := mu_split s2
  have m3 := mu_split s3
  have m4 := mu_split s4
  have m5 := mu_split s5
  have m6 := mu_split s6
  have a0 := le_B2 s0.p1 s1.p1 s3.p1
  have b0 := le_B1 s0.p1 s1.p1
  have c0 := le_B0 s0.p1
  have a1 := le_B2 s0.p2 s2.p1 s6.p1
  have b1 := le_B1 s0.p2 s2.p1
  have c1 := le_B0 s0.p2
  have a2 := le_B2 s1.p2 s5.p1 s6.p2
  have b2 := le_B1 s1.p2 s5.p1
  have c2 := le_B0 s1.p2
  have a3 := le_B2 s0.p3 s4.p1 s5.p2
  have b3 := le_B1 s0.p3 s4.p1
  have c3 := le_B0 s0.p3
  have a4 := le_B2 s3.p2 s4.p2 s6.p3
  have b4 := le_B1 s3.p2 s4.p2
  have c4 := le_B0 s3.p2
  have a5 := le_B2 s2.p2 s3.p3 s5.p3
  have b5 := le_B1 s2.p2 s3.p3
  have c5 := le_B0 s2.p2
  have a6 := le_B2 s1.p3 s2.p3 s4.p3
  have b6 := le_B1 s1.p3 s2.p3
  have c6 := le_B0 s1.p3
  have h := every_spec search s0
  simp only [test1, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · omega
  replace h := every_spec h s1
  simp only [test2, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · omega
  replace h := every_spec h s2
  simp only [test3, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · omega
  replace h := every_spec h s3
  simp only [test4, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · omega
  replace h := every_spec h s4
  simp only [test5, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · omega
  replace h := every_spec h s5
  simp only [test6, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · omega
  replace h := every_spec h s6
  simp only [test7, Nat.blt_eq] at h
  omega

end Rendezvous.Search
