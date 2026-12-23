import Rendezvous.Theorem1

/-!
# Two copies of a map, and the Heawood graph (Corollary 1)

`double M` has a black and a white copy of every vertex of `M`. Black `u` and white `v` are
adjacent when `v ∈ M.N u`. Starts of different colours never meet, so the score on `double M`
is the sum of two scores on `M`.
-/

open Finset Matrix
open scoped BigOperators ComplexOrder

set_option linter.unusedSectionVars false

namespace Rendezvous

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The bipartite double of a map. The first coordinate is the colour. -/
def double (M : RMap V) : RMap (Bool × V) where
  N u := (M.N u.2).map ⟨fun v => (!u.1, v), fun v w h => (Prod.ext_iff.1 h).2⟩
  symm := by
    rintro ⟨c, u⟩ ⟨d, v⟩ h
    simp only [mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h ⊢
    obtain ⟨w, hw, h1, rfl⟩ := h
    exact ⟨u, M.symm _ _ hw, by rw [← h1, Bool.not_not], rfl⟩
  nonempty u := (M.nonempty u.2).map

theorem mem_double {M : RMap V} {c d : Bool} {u v : V} :
    (d, v) ∈ (double M).N (c, u) ↔ d = !c ∧ v ∈ M.N u := by
  simp only [double, mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, h1, rfl⟩; exact ⟨h1.symm, hw⟩
  · rintro ⟨h1, h2⟩; exact ⟨v, h2, h1.symm, rfl⟩

variable {r : ℕ}

/-- The behaviour of agents who all start at vertices of colour `c`. -/
def side (c : Bool) (P : Behaviour r (Bool × V) (Bool × V)) : Behaviour r V V :=
  fun y b => P (fun i => (c, y i)) fun i => (!c, b i)

theorem allows_side (R : Rule) (c : Bool) (y : Fin r → V) :
    R.Allows (fun i => (c, y i)) ↔ R.Allows y := by
  cases R
  · exact Iff.rfl
  · exact ⟨fun h i j hij => h (by simp [hij]), fun h i j hij => h (Prod.ext_iff.1 hij).2⟩

theorem score_double {M : RMap V} (R : Rule) {P : Behaviour r (Bool × V) (Bool × V)}
    (hP : ∀ x, R.Allows x → ∀ a, P x a ≠ 0 → ∀ i, a i ∈ (double M).N (x i)) :
    score R P = score R (side false P) + score R (side true P) := by
  have key : ∀ c : Bool, (∑ x : Fin r → Bool × V,
      if R.Allows x then ∑ b : V, P x (fun _ => (!c, b)) else 0) = score R (side c P) := by
    intro c
    unfold score side
    rw [sum_filter]
    symm
    refine Fintype.sum_of_injective (fun (y : Fin r → V) i => (c, y i)) (fun y z h => ?_) _ _
      (fun x hx => ?_) fun y => ?_
    · funext i; exact (Prod.ext_iff.1 (congrFun h i)).2
    · split_ifs with hR
      · refine sum_eq_zero fun b _ => ?_
        by_contra h0
        refine hx ⟨fun i => (x i).2, ?_⟩
        funext i
        have := hP x hR _ h0 i
        have h1 := (mem_double (M := M) (c := (x i).1) (u := (x i).2)).1 this
        exact Prod.ext (by simpa using h1.1) rfl
      · rfl
    · exact if_congr (allows_side R c y).symm rfl rfl
  rw [← key false, ← key true, ← sum_add_distrib]
  unfold score
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]; rfl
  · simp

/-! ### Classical -/

/-- Use a deterministic strategy on both colours. -/
def doubleDet (f : Fin r → V → V) : Fin r → Bool × V → Bool × V :=
  fun i u => (!u.1, f i u.2)

theorem side_det (c : Bool) (f : Fin r → Bool × V → Bool × V)
    (hf : ∀ i u, (f i u).1 = !u.1) :
    side c (det f) = det fun i v => (f i (c, v)).2 := by
  funext y b
  unfold side det
  refine if_congr ?_ rfl rfl
  simp only [funext_iff]
  exact forall_congr' fun i => by
    rw [Prod.ext_iff]; simp [hf]

theorem legal_det {N : V → Finset V} {f : Fin r → V → V} (hf : ∀ i x, f i x ∈ N x) (R : Rule) :
    ∀ x, R.Allows x → ∀ a, det f x a ≠ 0 → ∀ i, a i ∈ N (x i) :=
  (isClassical_det R hf).isNoSignalling.legal

theorem classical_double {M : RMap V} {R : Rule} {B : ℕ}
    (hB : ∀ f : Fin r → V → V, (∀ i x, f i x ∈ M.N x) → detScore R f ≤ B)
    (f : Fin r → Bool × V → Bool × V) (hf : ∀ i u, f i u ∈ (double M).N u) :
    detScore R f ≤ 2 * B := by
  have h1 : ∀ i u, (f i u).1 = !u.1 ∧ (f i u).2 ∈ M.N u.2 := fun i u =>
    (mem_double (M := M) (c := u.1) (u := u.2)).1 (hf i u)
  have h2 := score_double (M := M) R (legal_det hf R)
  rw [side_det _ _ fun i u => (h1 i u).1, side_det _ _ fun i u => (h1 i u).1,
    score_det, score_det, score_det] at h2
  have h3 := hB _ fun i v => (h1 i (false, v)).2
  have h4 := hB _ fun i v => (h1 i (true, v)).2
  have h5 : detScore R f = detScore R (fun i v => (f i (false, v)).2) +
      detScore R (fun i v => (f i (true, v)).2) := by exact_mod_cast h2
  omega

theorem score_doubleDet {M : RMap V} (R : Rule) {f : Fin r → V → V}
    (hf : ∀ i x, f i x ∈ M.N x) : score R (det (doubleDet f)) = 2 * score R (det f) := by
  have hl : ∀ i u, doubleDet f i u ∈ (double M).N u := fun i u =>
    (mem_double (M := M) (c := u.1) (u := u.2)).2 ⟨rfl, hf i u.2⟩
  rw [score_double (M := M) R (legal_det hl R), side_det _ _ fun _ _ => rfl,
    side_det _ _ fun _ _ => rfl]
  change score R (det f) + score R (det f) = _
  ring

/-! ### Quantum -/

/-- Use a quantum strategy on both colours. -/
def QuantumStrategy.double {M : RMap V} (Q : QuantumStrategy r M.N) :
    QuantumStrategy r (Rendezvous.double M).N where
  dim := Q.dim
  ρ := Q.ρ
  M i u a := if a.1 = !u.1 then Q.M i u.2 a.2 else 0
  state_pos := Q.state_pos
  state_trace := Q.state_trace
  meas_pos i u a := by
    split_ifs; exacts [Q.meas_pos _ _ _, Matrix.PosSemidef.zero]
  meas_sum i u := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have := Q.meas_sum i u.2
    cases h : u.1 <;> simp [this]
  meas_legal i u a h := by
    split_ifs with h1
    · exact Q.meas_legal _ _ _ fun h2 =>
        h ((mem_double (M := M) (c := u.1) (d := a.1) (u := u.2) (v := a.2)).2 ⟨h1, h2⟩)
    · rfl

/-- The behaviour of the doubled strategy. -/
def doubleBeh (P : Behaviour r V V) : Behaviour r (Bool × V) (Bool × V) := fun x a =>
  if ∀ i, (a i).1 = !(x i).1 then P (fun i => (x i).2) fun i => (a i).2 else 0

theorem realizes_double {M : RMap V} {Q : QuantumStrategy r M.N} {P : Behaviour r V V}
    (h : Q.Realizes .free P) (R : Rule) : Q.double.Realizes R (doubleBeh P) := by
  intro x _ a
  unfold doubleBeh QuantumStrategy.born QuantumStrategy.double
  dsimp only
  split_ifs with hc
  · rw [h _ trivial]
    unfold QuantumStrategy.born
    simp only [hc, if_true]
  · push_neg at hc
    obtain ⟨i, hi⟩ := hc
    have : (tensor fun i => if (a i).1 = !(x i).1 then Q.M i (x i).2 (a i).2 else 0) = 0 := by
      ext p q
      refine prod_eq_zero (mem_univ i) ?_
      change (if (a i).1 = !(x i).1 then Q.M i (x i).2 (a i).2 else 0) (p i) (q i) = 0
      rw [if_neg hi]; rfl
    rw [this, Matrix.mul_zero, Matrix.trace_zero]; simp

theorem score_doubleBeh {M : RMap V} {Q : QuantumStrategy r M.N} {P : Behaviour r V V}
    (h : Q.Realizes .free P) (R : Rule) : score R (doubleBeh P) = 2 * score R P := by
  rw [score_double (M := M) R
    (IsQuantum.isNoSignalling ⟨Q.double, realizes_double h R⟩).legal]
  have : ∀ c, side c (doubleBeh P) = P := fun c => by
    funext y b; simp [side, doubleBeh]
  rw [this, this]; ring

end Rendezvous
