import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Forests seen from a root

Choose a root in every component of a forest and let `depth` be the distance to it.
`exists_parent` says that a walk from `i` to another vertex that is not deeper than `i`
passes through one fixed vertex, the parent of `i`.
-/

namespace Rendezvous

variable {V : Type*} (G : SimpleGraph V)

/-- The chosen root of the component of `v`. -/
noncomputable def root (v : V) : V := (G.connectedComponentMk v).out

/-- The distance to the root. -/
noncomputable def depth (v : V) : ℕ := G.dist v (root G v)

theorem reachable_root (v : V) : G.Reachable v (root G v) :=
  (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).symm

variable {G}

theorem root_eq {u v : V} (h : G.Reachable u v) : root G u = root G v := by
  unfold root; rw [SimpleGraph.ConnectedComponent.sound h]

/-- A walk that misses `i` or `p` does not use the edge between them. -/
theorem reachable_avoid {i p : V} : ∀ {u v : V} (w : G.Walk u v),
    i ∉ w.support ∨ p ∉ w.support →
      (G \ SimpleGraph.fromEdgeSet {s(i, p)}).Reachable u v
  | _, _, .nil, _ => .refl _
  | u, v, .cons (v := u') h w, hw => by
    have h1 : (G \ SimpleGraph.fromEdgeSet {s(i, p)}).Adj u u' := by
      rw [SimpleGraph.sdiff_adj]
      refine ⟨h, fun h' => ?_⟩
      have hu : u' ∈ w.support := w.start_mem_support
      rw [SimpleGraph.fromEdgeSet_adj] at h'
      have he := h'.1
      simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk] at he
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    refine h1.reachable.trans (reachable_avoid w ?_)
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
    tauto

theorem exists_parent (hG : G.IsAcyclic) (i : V) : ∃ p : V, ∀ k : V, k ≠ i →
    depth G k ≤ depth G i → ∀ w : G.Walk i k,
      p ∈ w.support ∧ G.Adj i p ∧ depth G p < depth G i := by
  classical
  obtain ⟨q, hq⟩ := (reachable_root G i).exists_walk_length_eq_dist
  replace hq : q.length = depth G i := hq
  generalize hro : root G i = o at q hq
  cases q with
  | nil =>
    -- `i` is its own root
    refine ⟨i, fun k hk hd w => absurd ?_ hk⟩
    have h0 : depth G i = 0 := hq.symm
    have hr : root G k = root G i := (root_eq ⟨w⟩).symm
    have hk0 : G.dist k (root G k) = 0 := by unfold depth at hd h0; omega
    have h1 := ((reachable_root G k).dist_eq_zero_iff).1 hk0
    rw [h1, hr, hro]
  | @cons _ p _ hadj q' =>
    have hlen : q'.length + 1 = depth G i := hq
    have hrp : root G p = root G i := (root_eq hadj.reachable).symm
    have hdp : depth G p < depth G i := by
      have : depth G p ≤ q'.length := by unfold depth; rw [hrp, hro]; exact SimpleGraph.dist_le q'
      omega
    refine ⟨p, fun k hk hd w => ⟨?_, hadj, hdp⟩⟩
    by_contra hp
    have hrk : root G k = root G i := (root_eq ⟨w⟩).symm
    obtain ⟨t, ht⟩ := (reachable_root G k).exists_walk_length_eq_dist
    -- the shortest walks from `k` and `p` to the root miss `i`
    have hit : i ∉ t.support := by
      intro hi
      have hs := congrArg SimpleGraph.Walk.length (t.take_spec hi)
      rw [SimpleGraph.Walk.length_append] at hs
      have h1 : depth G i ≤ (t.dropUntil i hi).length := by
        unfold depth; rw [← hrk]; exact SimpleGraph.dist_le _
      have h2 : (t.takeUntil i hi).length ≠ 0 := fun h =>
        hk (SimpleGraph.Walk.eq_of_length_eq_zero h)
      have h3 : t.length = depth G k := ht
      omega
    have hiq : i ∉ q'.support := by
      intro hi
      have hs := congrArg SimpleGraph.Walk.length (q'.take_spec hi)
      rw [SimpleGraph.Walk.length_append] at hs
      have h1 : depth G i ≤ (q'.dropUntil i hi).length := by
        unfold depth; rw [hro]; exact SimpleGraph.dist_le _
      omega
    have r1 := reachable_avoid (i := i) (p := p) w (Or.inr hp)
    have r2 := reachable_avoid (i := i) (p := p) t (Or.inl hit)
    have r3 := reachable_avoid (i := i) (p := p) q' (Or.inl hiq)
    rw [hrk, hro] at r2
    have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG) hadj
    exact (SimpleGraph.isBridge_iff.1 hb).2 ((r1.trans r2).trans r3.symm)

end Rendezvous
