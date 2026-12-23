import Rendezvous.Theorem1
import Rendezvous.Heawood
import Rendezvous.Corollaries
import Rendezvous.ClassicalQuantum
import Rendezvous.Biased

/-!
# The statements of the paper

Every numbered result of the paper is stated here with the definitions of `Defs.lean`, `M7`
(`Fano.lean`), `double` (`Heawood.lean`), `Fano.data` (`Theorem1.lean`), `biasedStarts`
(`Biased.lean`) and `TwoEntangled` (below). The proofs are short because the work is in the
other files.
-/

open Finset Matrix
open scoped BigOperators

namespace Rendezvous

/-! ## Theorem 1 -/

/-- The number of allowed starting triples on seven vertices. -/
theorem card_starts : #{x : Fin 3 → Fin 7 | Rule.distinct.Allows x} = 210 := by decide +kernel

/-- **Theorem 1(a).** The largest classical score is 7. -/
theorem theorem1a : IsGreatest
    {s : ℝ | ∃ P : Behaviour 3 (Fin 7) (Fin 7), IsClassical M7.N .distinct P ∧
      s = score .distinct P} 7 := classical_optimum

/-- Theorem 1(a) as a winning probability: the best classical value is `1 / 30`. -/
theorem theorem1a_prob : IsGreatest
    {q : ℝ | ∃ P : Behaviour 3 (Fin 7) (Fin 7), IsClassical M7.N .distinct P ∧
      q = winProb .distinct P} (1 / 30) := by
  have h : ∀ P : Behaviour 3 (Fin 7) (Fin 7), winProb .distinct P = score .distinct P / 210 := by
    intro P; unfold winProb; rw [card_starts]; norm_num
  obtain ⟨⟨P, hP, h7⟩, hle⟩ := theorem1a
  refine ⟨⟨P, hP, by rw [h, ← h7]; norm_num⟩, ?_⟩
  rintro q ⟨P', hP', rfl⟩
  have := hle ⟨P', hP', rfl⟩
  rw [h]; linarith

/-- The strategies of the paper: a quantum strategy with real entries in which agents 1 and 2
hold three-level systems, agent 3 holds a system of dimension 1, which carries no information,
and agent 3 moves according to a function `g`. -/
def TwoEntangled {V : Type*} [Fintype V] [DecidableEq V] {N : V → Finset V}
    (Q : QuantumStrategy 3 N) (P : Behaviour 3 V V) : Prop :=
  Q.IsReal ∧ Q.dim 0 = 3 ∧ Q.dim 1 = 3 ∧ Q.dim 2 = 1 ∧
    ∃ g : V → V, ∀ x a, P x a ≠ 0 → a 2 = g (x 2)

theorem data_twoEntangled {N : Fin 7 → Finset (Fin 7)} (D : PairData N) :
    TwoEntangled D.strategy D.behaviour := by
  refine ⟨⟨fun p q => ?_, fun i x a p q => ?_⟩, rfl, rfl, rfl, D.g, fun x a h => ?_⟩
  · change (D.vec p * star (D.vec q)).im = 0
    simp [PairData.vec]
  · match i with
    | 0 => exact Complex.ofReal_im _
    | 1 => exact Complex.ofReal_im _
    | 2 =>
      change ((if a = D.g x then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) p q).im = 0
      split_ifs
      · rw [Matrix.one_apply]; split_ifs <;> simp
      · simp
  · by_contra hc
    exact h (if_neg hc)

/-- The largest value of the family (7), attained. -/
theorem exists_optimal : ∃ p r c s : ℝ, 2 * p ^ 2 + r ^ 2 = 1 ∧ c ^ 2 + s ^ 2 = 1 ∧
    2 * p ^ 2 * (6 + c ^ 2) + r ^ 2 * (4 + 2 * c ^ 2) + 4 * p * r * c * s =
      (38 + 8 * √2) / 7 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hlt : √2 < 3 / 2 := by nlinarith
  have hgt : 7 / 5 < √2 := by nlinarith
  -- `c ^ 2 = C`, `s ^ 2 = 1 - C`
  set C : ℝ := (2 + 3 * √2) / 7 with hC
  have hC0 : 0 ≤ C := by positivity
  have hC1 : 0 ≤ 1 - C := by rw [hC]; linarith
  have hc : √C ^ 2 = C := Real.sq_sqrt hC0
  have hs : √(1 - C) ^ 2 = 1 - C := Real.sq_sqrt hC1
  set L : ℝ := (38 + 8 * √2) / 7 with hL
  -- the eigenvector `(2 c s, L - 6 - C)` for the variables `(p, r)`, before normalization
  set u : ℝ := √C * √(1 - C) with hu
  set v : ℝ := L - 6 - C with hv
  have hu2 : u ^ 2 = C * (1 - C) := by rw [hu, mul_pow, hc, hs]
  have hn : 0 < 2 * u ^ 2 + v ^ 2 := by
    have : 0 < v := by rw [hv, hL, hC]; linarith
    positivity
  set n : ℝ := √(2 * u ^ 2 + v ^ 2) with hn'
  have hn2 : n ^ 2 = 2 * u ^ 2 + v ^ 2 := Real.sq_sqrt hn.le
  have hn0 : n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  refine ⟨u / n, v / n, √C, √(1 - C), ?_, by rw [hc, hs]; ring, ?_⟩
  · field_simp; rw [hn2]
  · rw [hc]
    have e : 2 * (u / n) ^ 2 * (6 + C) + (v / n) ^ 2 * (4 + 2 * C) +
        4 * (u / n) * (v / n) * √C * √(1 - C) =
        (2 * u ^ 2 * (6 + C) + v ^ 2 * (4 + 2 * C) + 4 * u ^ 2 * v) / n ^ 2 := by
      rw [hu]; field_simp; ring
    rw [e, hn2, div_eq_iff hn.ne', hu2]
    rw [hv, hL, hC]
    ring_nf
    have h3 : (√2) ^ 3 = 2 * √2 := by rw [pow_succ, h2]
    simp only [h2, h3]
    ring

/-- No other choice of the state and the angle in the family does better. -/
theorem family_le (p r c s : ℝ) (hp : 2 * p ^ 2 + r ^ 2 = 1) (hc : c ^ 2 + s ^ 2 = 1) :
    score .distinct (Fano.data p r c s hp hc).behaviour ≤ (38 + 8 * √2) / 7 := by
  rw [Fano.score_family]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hgt : 7 / 5 < √2 := by nlinarith
  have hC1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  set L : ℝ := (38 + 8 * √2) / 7 with hL
  have hX : 0 < L - 6 - c ^ 2 := by rw [hL]; linarith
  -- twice the first pivot times the gap is a sum of squares
  have key : 2 * (L - 6 - c ^ 2) *
      (L * (2 * p ^ 2 + r ^ 2) - (2 * p ^ 2 * (6 + c ^ 2) + r ^ 2 * (4 + 2 * c ^ 2) +
        4 * p * r * c * s)) =
      (2 * (L - 6 - c ^ 2) * p - 2 * r * c * s) ^ 2 +
        8 * r ^ 2 * (c ^ 2 - (2 + 3 * √2) / 7) ^ 2 := by
    have hs : s ^ 2 = 1 - c ^ 2 := by linarith
    have e : (2 * (L - 6 - c ^ 2) * p - 2 * r * c * s) ^ 2 =
        4 * (L - 6 - c ^ 2) ^ 2 * p ^ 2 - 8 * (L - 6 - c ^ 2) * p * r * c * s +
          4 * r ^ 2 * c ^ 2 * (1 - c ^ 2) := by rw [← hs]; ring
    rw [e, hL]
    linear_combination (8 / 7 * r ^ 2) * h2
  have h3 : 0 ≤ L * (2 * p ^ 2 + r ^ 2) - (2 * p ^ 2 * (6 + c ^ 2) + r ^ 2 * (4 + 2 * c ^ 2) +
      4 * p * r * c * s) := by
    refine le_of_not_lt fun hneg => ?_
    have := mul_neg_of_pos_of_neg (mul_pos two_pos hX) hneg
    rw [key] at this
    nlinarith [sq_nonneg (2 * (L - 6 - c ^ 2) * p - 2 * r * c * s),
      mul_nonneg (sq_nonneg r) (sq_nonneg (c ^ 2 - (2 + 3 * √2) / 7))]
  rw [hp, mul_one] at h3
  linarith

/-- **Theorem 1(b).** A quantum strategy with score `317 / 45`. -/
theorem theorem1b : ∃ (Q : QuantumStrategy 3 M7.N) (P : Behaviour 3 (Fin 7) (Fin 7)),
    Q.Realizes .distinct P ∧ TwoEntangled Q P ∧ score .distinct P = 317 / 45 := by
  have h10 : (√10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hc : (3 / √10) ^ 2 + (1 / √10) ^ 2 = 1 := by rw [div_pow, div_pow, h10]; norm_num
  let D := Fano.data (2 / 3) (1 / 3) (3 / √10) (1 / √10) (by norm_num) hc
  refine ⟨D.strategy, D.behaviour, D.realizes _, data_twoEntangled D, ?_⟩
  have e1 : (3 / √10) ^ 2 = 9 / 10 := by rw [div_pow, h10]; norm_num
  have e2 : (3 / √10) * (1 / √10) = 3 / 10 := by
    rw [div_mul_div_comm, ← sq, h10]; norm_num
  rw [Fano.score_family, e1, mul_assoc _ (3 / √10), e2]
  norm_num

/-- **Theorem 1(c).** A quantum strategy with score `(38 + 8 √2) / 7`. -/
theorem theorem1c : ∃ (Q : QuantumStrategy 3 M7.N) (P : Behaviour 3 (Fin 7) (Fin 7)),
    Q.Realizes .distinct P ∧ TwoEntangled Q P ∧ score .distinct P = (38 + 8 * √2) / 7 ∧
      winProb .distinct P = (19 + 4 * √2) / 735 := by
  obtain ⟨p, r, c, s, hp, hc, h⟩ := exists_optimal
  let D := Fano.data p r c s hp hc
  have hs : score .distinct D.behaviour = (38 + 8 * √2) / 7 := by
    rw [Fano.score_family, h]
  refine ⟨D.strategy, D.behaviour, D.realizes _, data_twoEntangled D, hs, ?_⟩
  unfold winProb
  rw [hs, card_starts]
  norm_num; ring

/-- Three agents gain from entanglement on `M7`. -/
theorem quantum_advantage : ∃ P : Behaviour 3 (Fin 7) (Fin 7), IsQuantum M7.N .distinct P ∧
    ∀ P' : Behaviour 3 (Fin 7) (Fin 7), IsClassical M7.N .distinct P' →
      winProb .distinct P' < winProb .distinct P := by
  obtain ⟨Q, P, h1, -, -, h4⟩ := theorem1c
  refine ⟨P, ⟨Q, h1⟩, fun P' hP' => ?_⟩
  have h5 := theorem1a_prob.2 ⟨P', hP', rfl⟩
  have h6 : (7 : ℝ) / 5 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [h4]; linarith

/-! ## Theorem 2: one classical agent -/

/-- A strategy whose agent 3 has a system of dimension 1 gives a behaviour with a classical
agent. -/
theorem isOneClassical_of_realizes {N : Fin 7 → Finset (Fin 7)} {Q : QuantumStrategy 3 N}
    {P : Behaviour 3 (Fin 7) (Fin 7)} (h : Q.Realizes .distinct P) (hd : Q.dim 2 = 1) :
    IsOneClassical N .distinct P :=
  ⟨1, fun _ => 1, fun _ => Q, fun _ => zero_le_one, by simp, fun _ => ⟨2, hd⟩,
    fun x hx a => by simp [h x hx a]⟩

/-- **Theorem 2.** If some agent is classical, the largest score is `(38 + 8 √2) / 7`. The
other two agents may share any state of finite dimension and use any measurements. -/
theorem theorem2 : IsGreatest
    {s : ℝ | ∃ P : Behaviour 3 (Fin 7) (Fin 7), IsOneClassical M7.N .distinct P ∧
      s = score .distinct P} ((38 + 8 * √2) / 7) := by
  constructor
  · obtain ⟨Q, P, h1, h2, h3, -⟩ := theorem1c
    exact ⟨P, isOneClassical_of_realizes h1 h2.2.2.2.1, h3.symm⟩
  · rintro s ⟨P, hP, rfl⟩
    exact Fano.score_le_of_oneClassical hP

/-- Theorem 2 as a winning probability. -/
theorem theorem2_prob {P : Behaviour 3 (Fin 7) (Fin 7)}
    (hP : IsOneClassical M7.N .distinct P) : winProb .distinct P ≤ (19 + 4 * √2) / 735 := by
  have h := Fano.score_le_of_oneClassical hP
  unfold winProb
  rw [card_starts, div_le_iff₀ (by norm_num)]
  refine h.trans (le_of_eq ?_)
  norm_num; ring

/-! ## Theorem 3: biased starts -/

theorem legal_of_realizes {N : Fin 7 → Finset (Fin 7)} {Q : QuantumStrategy 3 N}
    {P : Behaviour 3 (Fin 7) (Fin 7)} (h : Q.Realizes .distinct P) :
    ∀ x, Rule.distinct.Allows x → ∀ a, P x a ≠ 0 → ∀ i, a i ∈ N (x i) :=
  (IsQuantum.isNoSignalling ⟨Q, h⟩).legal

/-- **Theorem 3(a).** With the biased starts the best classical winning probability is
`2 / 9`. -/
theorem theorem3a : IsGreatest
    {q : ℝ | ∃ P : Behaviour 3 (Fin 7) (Fin 7), IsClassical M7.N .distinct P ∧
      q = winProbOf biasedStarts P} (2 / 9) := by
  constructor
  · have h := isClassical_det .distinct Fano.biasedBest_legal
    refine ⟨_, h, ?_⟩
    rw [Fano.winProbOf_biasedStarts h.isNoSignalling.legal, Fano.weightedScore_det,
      Fano.biasedBest_count]
    norm_num
  · rintro q ⟨P, hP, rfl⟩
    rw [Fano.winProbOf_biasedStarts hP.isNoSignalling.legal]
    linarith [Fano.biasedScore_le_of_classical hP]

/-- **Theorem 3(b).** With the biased starts a quantum strategy of the same form wins with
probability `44 / 189`. -/
theorem theorem3b : ∃ (Q : QuantumStrategy 3 M7.N) (P : Behaviour 3 (Fin 7) (Fin 7)),
    Q.Realizes .distinct P ∧ TwoEntangled Q P ∧ winProbOf biasedStarts P = 44 / 189 := by
  obtain ⟨p, r, c, s, hp, hc, h⟩ := Fano.exists_biased_optimal
  let D := Fano.data p r c s hp hc
  refine ⟨D.strategy, D.behaviour, D.realizes _, data_twoEntangled D, ?_⟩
  rw [Fano.winProbOf_biasedStarts (legal_of_realizes (D.realizes _)), Fano.biasedScore_family, h]
  norm_num

/-- The strategy of Theorem 3(b) is the one of Table 1 with `α² = 2 p² = 4 / 7`, `β = r`,
`c² = 6 / 7` and all four numbers positive. -/
theorem theorem3b_explicit : ∃ (p r c s : ℝ) (hp : 2 * p ^ 2 + r ^ 2 = 1)
    (hc : c ^ 2 + s ^ 2 = 1), (0 < p ∧ 0 < r ∧ 0 < c ∧ 0 < s) ∧ 2 * p ^ 2 = 4 / 7 ∧
      c ^ 2 = 6 / 7 ∧ winProbOf biasedStarts (Fano.data p r c s hp hc).behaviour = 44 / 189 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : (√7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp, hc, h⟩ := Fano.biased_optimal
  refine ⟨√2 / √7, √3 / √7, √2 * √3 / √7, 1 / √7, hp, hc, ⟨by positivity, by positivity,
    by positivity, by positivity⟩, ?_, ?_, ?_⟩
  · rw [div_pow, h2, h7]; norm_num
  · rw [div_pow, mul_pow, h2, h3, h7]; norm_num
  · rw [Fano.winProbOf_biasedStarts (legal_of_realizes ((Fano.data _ _ _ _ hp hc).realizes _)),
      Fano.biasedScore_family, h]
    norm_num

/-- **Theorem 3(c).** With the biased starts `44 / 189` is the largest winning probability if
some agent is classical. -/
theorem theorem3c : IsGreatest
    {q : ℝ | ∃ P : Behaviour 3 (Fin 7) (Fin 7), IsOneClassical M7.N .distinct P ∧
      q = winProbOf biasedStarts P} (44 / 189) := by
  constructor
  · obtain ⟨Q, P, h1, h2, h3⟩ := theorem3b
    exact ⟨P, isOneClassical_of_realizes h1 h2.2.2.2.1, h3.symm⟩
  · rintro q ⟨P, hP, rfl⟩
    have hl : ∀ x, Rule.distinct.Allows x → ∀ a, P x a ≠ 0 → ∀ i, a i ∈ M7.N (x i) := by
      obtain ⟨n, w, Q, -, -, -, hQ⟩ := hP
      intro x hx a ha i
      by_contra hi
      refine ha ?_
      have h0 : (P x a : ℂ) = 0 := by
        rw [hQ x hx a]
        refine sum_eq_zero fun j _ => ?_
        have : (tensor fun i => (Q j).M i (x i) (a i)) = 0 := by
          ext p q
          refine prod_eq_zero (mem_univ i) ?_
          change (Q j).M i (x i) (a i) (p i) (q i) = 0
          rw [(Q j).meas_legal i _ _ hi]; rfl
        unfold QuantumStrategy.born
        rw [this]; simp
      exact_mod_cast h0
    rw [Fano.winProbOf_biasedStarts hl]
    linarith [Fano.biasedScore_le_of_oneClassical hP]

/-! ## Corollary 1 -/

/-- The Heawood graph as a map. -/
abbrev heawood : RMap (Bool × Fin 7) := double M7

/-- The Heawood graph is the 3-regular graph on 14 vertices without cycles of length less
than 6. Here: no loops, degree 3, two colours, and no two common neighbours. -/
theorem heawood_spec : Fintype.card (Bool × Fin 7) = 14 ∧ (∀ v, v ∉ heawood.N v) ∧
    (∀ v, #(heawood.N v) = 3) ∧ (∀ u v, v ∈ heawood.N u → u.1 ≠ v.1) ∧
    ∀ u v, u ≠ v → #(heawood.N u ∩ heawood.N v) ≤ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem card_starts_heawood :
    #{x : Fin 3 → Bool × Fin 7 | Rule.distinct.Allows x} = 2184 := by decide +kernel

/-- **Corollary 1**, classical part. -/
theorem corollary1_classical : IsGreatest
    {s : ℝ | ∃ P : Behaviour 3 (Bool × Fin 7) (Bool × Fin 7),
      IsClassical heawood.N .distinct P ∧ s = score .distinct P} 14 := by
  constructor
  · refine ⟨det (doubleDet Fano.best), isClassical_det _ fun i u => ?_, ?_⟩
    · exact (mem_double (M := M7) (c := u.1) (u := u.2)).2 ⟨rfl, Fano.best_legal i u.2⟩
    · rw [score_doubleDet (M := M7) _ Fano.best_legal, score_det, Fano.best_score]; norm_num
  · rintro s ⟨P, hP, rfl⟩
    have := score_le_of_det (classical_double (M := M7) Fano.detScore_le) hP
    norm_num at this ⊢; exact this

/-- **Corollary 1**, quantum part. -/
theorem corollary1_quantum : ∃ P : Behaviour 3 (Bool × Fin 7) (Bool × Fin 7),
    IsQuantum heawood.N .distinct P ∧ score .distinct P = 2 * ((38 + 8 * √2) / 7) := by
  obtain ⟨p, r, c, s, hp, hc, h⟩ := exists_optimal
  let D := Fano.data p r c s hp hc
  refine ⟨doubleBeh D.behaviour, ⟨D.strategy.double, realizes_double (D.realizes .free) _⟩, ?_⟩
  rw [score_doubleBeh (D.realizes .free), Fano.score_family, h]

/-! ## Propositions 1 and 2 -/

/-- **Proposition 1.** If the intersection graph has treewidth at most `r - 1`, then `r` agents
gain nothing, even with no-signalling resources. -/
theorem proposition1 {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (M : RMap V)
    (h : TreewidthLE (intersectionGraph M.N) (r - 1)) : NoGain r M.N :=
  fun R _ hP => no_gain_of_treewidth hr M.nonempty R h hP

/-- **Proposition 2.** If the bipartite graph of starts and destinations is a forest, then no
number of agents gains anything, even with no-signalling resources. -/
theorem proposition2 {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r) (M : RMap V)
    (h : (moveGraph M.N).IsAcyclic) : NoGain r M.N :=
  fun R _ hP => no_gain_of_acyclic (by omega) M.nonempty R h hP

/-- Every quantum behaviour is no-signalling, so `NoGain` covers entanglement. -/
theorem NoGain.quantum {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {N : V → Finset V}
    (h : NoGain r N) (R : Rule) (P : Behaviour r V V) (hP : IsQuantum N R P) :
    ∃ Q : Behaviour r V V, IsClassical N R Q ∧ score R P ≤ score R Q :=
  h R P hP.isNoSignalling

/-! ## Corollary 2 -/

/-- **Corollary 2** for cycles without loops. -/
theorem corollary2_cycle {n r : ℕ} (hn : 3 ≤ n) (hr : 3 ≤ r) (M : RMap (Fin n))
    (hM : ∀ u v, v ∈ M.N u ↔ (SimpleGraph.cycleGraph n).Adj u v) : NoGain r M.N :=
  proposition1 (by omega) M ((treewidth_cycle hn M hM).mono (by omega))

/-- **Corollary 2** for paths. The hypothesis says nothing about `u = v`, so any set of
vertices may carry loops. -/
theorem corollary2_path {n r : ℕ} (hr : 3 ≤ r) (M : RMap (Fin n))
    (hM : ∀ u v : Fin n, u ≠ v → (v ∈ M.N u ↔ (SimpleGraph.pathGraph n).Adj u v)) :
    NoGain r M.N :=
  proposition1 (by omega) M ((treewidth_path M fun u v h =>
    (hM u v h).trans SimpleGraph.pathGraph_adj).mono (by omega))

/-- The remark after Proposition 2: two or more agents gain nothing on a tree, or a forest,
without loops. -/
theorem no_gain_on_trees {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (T : SimpleGraph V) (hT : T.IsAcyclic) (M : RMap V)
    (hM : ∀ u v, v ∈ M.N u ↔ T.Adj u v) : NoGain r M.N :=
  fun R _ hP => no_gain_of_leaf (by omega) M.nonempty R (leafCondition_of_acyclic T hT M.N hM) hP

end Rendezvous
