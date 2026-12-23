import Rendezvous.Defs
import Rendezvous.Dist
import Rendezvous.Forest
import Mathlib.Data.Fintype.Perm

/-!
# When no gain is possible (Propositions 1 and 2)

A no-signalling behaviour is first made symmetric under permutations of the agents. Then the
moves for the starts in a small set have a joint distribution that depends on nothing else
(`loc_same`). These local distributions are glued along a tree (Proposition 1) or along a
forest (Proposition 2).
-/

open Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace Rendezvous

variable {r : ℕ} {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-! ## Symmetrization -/

/-- The average of a behaviour over all permutations of the agents. -/
noncomputable def symz (P : Behaviour r X A) : Behaviour r X A := fun x a =>
  (∑ σ : Equiv.Perm (Fin r), P (x ∘ σ) (a ∘ σ)) / Fintype.card (Equiv.Perm (Fin r))

theorem Rule.Allows.comp {R : Rule} {x : Fin r → X} (h : R.Allows x) (σ : Equiv.Perm (Fin r)) :
    R.Allows (x ∘ σ) := by
  cases R
  · trivial
  · exact Function.Injective.comp h σ.injective

/-- Composition with a permutation, as a bijection on tuples. -/
def permEquiv (B : Type*) (σ : Equiv.Perm (Fin r)) : (Fin r → B) ≃ (Fin r → B) where
  toFun a := a ∘ σ
  invFun a := a ∘ σ.symm
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

theorem symz_perm (P : Behaviour r X A) (τ : Equiv.Perm (Fin r)) (x a) :
    symz P (x ∘ τ) (a ∘ τ) = symz P x a := by
  unfold symz
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by
    simp [Function.comp_assoc, Equiv.Perm.coe_mul]

theorem card_perm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin r)) := by
  exact_mod_cast Fintype.card_pos

theorem score_symz (R : Rule) (P : Behaviour r X A) : score R (symz P) = score R P := by
  have key : ∀ σ : Equiv.Perm (Fin r),
      (∑ x : Fin r → X with R.Allows x, ∑ a : A, P (x ∘ σ) ((fun _ => a) ∘ σ)) = score R P := by
    intro σ
    unfold score
    refine sum_equiv (permEquiv X σ) (fun x => ?_) fun x _ => rfl
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => h.comp σ, fun h => ?_⟩
    have := h.comp σ.symm
    simpa [permEquiv, Function.comp_assoc] using this
  unfold score symz
  simp only [← sum_div]
  rw [div_eq_iff card_perm_pos.ne']
  calc _ = ∑ σ : Equiv.Perm (Fin r),
        ∑ x : Fin r → X with R.Allows x, ∑ a : A, P (x ∘ σ) ((fun _ => a) ∘ σ) := by
          symm
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
          rw [sum_congr rfl fun σ _ => key σ, sum_const, card_univ, nsmul_eq_mul, mul_comm]
          rfl

theorem IsNoSignalling.symz {N : X → Finset A} {R : Rule} {P : Behaviour r X A}
    (h : IsNoSignalling N R P) : IsNoSignalling N R (symz P) where
  nonneg x hx a := div_nonneg (sum_nonneg fun σ _ => h.nonneg _ (hx.comp σ) _) card_perm_pos.le
  total x hx := by
    unfold Rendezvous.symz
    rw [← sum_div, div_eq_one_iff_eq card_perm_pos.ne', sum_comm]
    have : ∀ σ : Equiv.Perm (Fin r), ∑ a : Fin r → A, P (x ∘ σ) (a ∘ σ) = 1 := fun σ =>
      (Equiv.sum_comp (permEquiv A σ) (P (x ∘ σ))).trans (h.total _ (hx.comp σ))
    rw [sum_congr rfl fun σ _ => this σ]; simp
  legal x hx a ha i := by
    unfold Rendezvous.symz at ha
    have : ∑ σ : Equiv.Perm (Fin r), P (x ∘ σ) (a ∘ σ) ≠ 0 := fun h0 => ha (by rw [h0, zero_div])
    obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero this
    simpa using h.legal _ (hx.comp σ) _ hσ (σ.symm i)
  marginal S x y hx hy hxy b := by
    unfold Rendezvous.symz
    simp only [← sum_div]
    congr 1
    rw [sum_comm, sum_comm (s := univ.filter _)]
    refine sum_congr rfl fun σ _ => ?_
    have key : ∀ z : Fin r → X,
        (∑ a : Fin r → A with ∀ i ∈ S, a i = b i, P (z ∘ σ) (a ∘ σ)) =
          ∑ a : Fin r → A with ∀ i ∈ S.map σ.symm.toEmbedding, a i = (b ∘ σ) i, P (z ∘ σ) a := by
      intro z
      refine sum_equiv (permEquiv A σ) (fun a => ?_) fun a _ => rfl
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm, permEquiv,
        Equiv.coe_fn_mk, Function.comp_apply]
      exact ⟨fun h i hi => h _ hi, fun h i hi => by simpa using h (σ.symm i) (by simpa using hi)⟩
    rw [key x, key y]
    refine h.marginal _ _ _ (hx.comp σ) (hy.comp σ) (fun i hi => ?_) _
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    simpa using hxy j hj

/-! ## Local distributions -/

section Local
variable [NeZero r] {N : X → Finset A} {R : Rule} {P : Behaviour r X A}

/-- The distribution of the moves of all agents for an allowed starting tuple. -/
def beh (h : IsNoSignalling N R P) (x : Fin r → X) (hx : R.Allows x) : Dist (Fin r → A) where
  w := P x
  nonneg := h.nonneg x hx
  total := h.total x hx

/-- An agent who starts at `s`, if there is one. -/
noncomputable def who (x : Fin r → X) (s : X) : Fin r := if h : ∃ i, x i = s then h.choose else 0

theorem who_spec {x : Fin r → X} {s : X} (h : ∃ i, x i = s) : x (who x s) = s := by
  unfold who; rw [dif_pos h]; exact h.choose_spec

/-- The joint distribution of the moves, one for each start. Starts outside the tuple are
irrelevant. -/
noncomputable def loc (h : IsNoSignalling N R P) (x : Fin r → X) (hx : R.Allows x) :
    Dist (X → A) := (beh h x hx).map fun a s => a (who x s)

/-- For a symmetric no-signalling behaviour, the local distributions agree wherever both
are meaningful. -/
theorem loc_same (h : IsNoSignalling N R P) (hs : ∀ (σ : Equiv.Perm (Fin r)) x a,
    P (x ∘ σ) (a ∘ σ) = P x a) {x y : Fin r → X} (hx : R.Allows x) (hy : R.Allows y)
    {T : Finset X} (hTx : ∀ s ∈ T, ∃ i, x i = s) (hTy : ∀ s ∈ T, ∃ i, y i = s) :
    SameOn T (loc h x hx) (loc h y hy) := by
  intro k
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin r) (β := Fin r)
    (t := univ) (by simp) (s := T.image (who x)) (f := fun i => who y (x i))
    (subset_univ _) (by
      intro i hi j hj hij
      simp only [coe_image, Set.mem_image, mem_coe] at hi hj
      obtain ⟨s, hs, rfl⟩ := hi
      obtain ⟨t, ht, rfl⟩ := hj
      simp only [who_spec (hTx s hs), who_spec (hTx t ht)] at hij
      rw [← who_spec (hTy s hs), ← who_spec (hTy t ht), hij])
  let σ : Equiv.Perm (Fin r) := g.trans (Equiv.subtypeUnivEquiv fun i => mem_univ i)
  have hσ : ∀ s ∈ T, σ (who x s) = who y s := by
    intro s hs
    have := hg (who x s) (mem_image_of_mem _ hs)
    rw [who_spec (hTx s hs)] at this
    exact this
  have hm := h.marginal (T.image (who x)) x (y ∘ σ) hx (hy.comp σ) (by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
    simp only [Function.comp_apply]
    rw [hσ s hs, who_spec (hTx s hs), who_spec (hTy s hs)]) (fun i => k (x i))
  have e1 : (loc h x hx).pr (Agree T k) =
      ∑ a : Fin r → A with ∀ i ∈ T.image (who x), a i = k (x i), P x a := by
    unfold loc
    rw [Dist.pr_map, sum_filter]
    refine sum_congr rfl fun a _ => if_congr ?_ rfl rfl
    simp only [Agree, forall_mem_image]
    exact forall₂_congr fun s hs => by rw [who_spec (hTx s hs)]
  have e2 : (loc h y hy).pr (Agree T k) =
      ∑ a : Fin r → A with ∀ i ∈ T.image (who x), a i = k (x i), P (y ∘ σ) a := by
    unfold loc
    rw [Dist.pr_map, sum_filter]
    refine Fintype.sum_equiv (permEquiv A σ) _ _ fun a => ?_
    refine if_congr ?_ (hs σ y a).symm rfl
    simp only [Agree, forall_mem_image, permEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    exact forall₂_congr fun s hs => by rw [who_spec (hTx s hs), hσ s hs]
  rw [e1, e2, hm]

theorem loc_legal (h : IsNoSignalling N R P) {x : Fin r → X} (hx : R.Allows x) {s : X}
    (hs : ∃ i, x i = s) {b : A} (hb : (loc h x hx).pr (fun f => f s = b) ≠ 0) : b ∈ N s := by
  unfold loc at hb
  rw [Dist.pr_map] at hb
  obtain ⟨a, ha, rfl⟩ := Dist.w_ne_zero_of_pr hb
  have := h.legal x hx a ha (who x s)
  rwa [who_spec hs] at this

theorem le_loc (h : IsNoSignalling N R P) {x : Fin r → X} (hx : R.Allows x) (a : A) :
    P x (fun _ => a) ≤ (loc h x hx).pr (Agree (univ.image x) fun _ => a) := by
  unfold loc
  rw [Dist.pr_map]
  exact (beh h x hx).w_le_pr (o := fun _ => a) fun s _ => rfl

/-- Any set of at most `r` starts occurs in an allowed starting tuple. -/
theorem exists_allowed (hex : ∃ x : Fin r → X, R.Allows x) (T : Finset X) (hT : #T ≤ r) :
    ∃ x : Fin r → X, R.Allows x ∧ ∀ s ∈ T, ∃ i, x i = s := by
  obtain ⟨x0, hx0⟩ := hex
  cases R
  · refine ⟨fun i => if hi : (i : ℕ) < #T then (T.equivFin.symm ⟨i, hi⟩ : X) else x0 i,
      trivial, fun s hs => ?_⟩
    refine ⟨⟨T.equivFin ⟨s, hs⟩, lt_of_lt_of_le (T.equivFin ⟨s, hs⟩).2 hT⟩, ?_⟩
    simp
  · have hc : r ≤ Fintype.card X := by
      simpa using Fintype.card_le_of_injective x0 hx0
    obtain ⟨T', hTT', -, hT'⟩ := Finset.exists_subsuperset_card_eq (subset_univ T) hT
      (by simpa using hc)
    refine ⟨fun i => ((T'.equivFinOfCardEq hT').symm i : X), ?_, fun s hs => ?_⟩
    · exact Subtype.val_injective.comp (T'.equivFinOfCardEq hT').symm.injective
    · exact ⟨T'.equivFinOfCardEq hT' ⟨s, hTT' hs⟩, by simp⟩

end Local

/-! ## Classical behaviours from one common random function -/

/-- All agents use the same function, drawn from `μ`. -/
noncomputable def common (μ : Dist (X → A)) : Behaviour r X A := fun x a =>
  μ.pr fun f => (fun i => f (x i)) = a

theorem isClassical_common {N : X → Finset A} (R : Rule) {μ : Dist (X → A)}
    (hμ : ∀ x b, μ.pr (fun f => f x = b) ≠ 0 → b ∈ N x) :
    IsClassical (r := r) N R (common μ) := by
  let ν : Dist (Fin r → X → A) := μ.map fun f _ => f
  refine ⟨ν.w, ν.nonneg, ν.total, fun F hF i x => ?_, fun x _ a => ?_⟩
  · rw [← ν.pr_eq, Dist.pr_map] at hF
    obtain ⟨f, hf, rfl⟩ := Dist.w_ne_zero_of_pr hF
    refine hμ x _ fun h0 => hf (le_antisymm ?_ (μ.nonneg f))
    exact h0 ▸ μ.w_le_pr (p := fun g => g x = f x) rfl
  · have := (μ.pr_map (fun f (_ : Fin r) => f) fun F => (fun i => F i (x i)) = a).symm
    unfold common
    rw [this]
    unfold Dist.pr
    exact sum_congr rfl fun F _ => by congr

theorem common_const (μ : Dist (X → A)) (x : Fin r → X) (a : A) :
    common μ x (fun _ => a) = μ.pr (Agree (univ.image x) fun _ => a) := by
  refine μ.pr_congr fun f _ => ?_
  simp [Agree, funext_iff]

/-- If there is no allowed tuple, every score is zero. -/
theorem score_eq_zero {R : Rule} (h : ¬ ∃ x : Fin r → X, R.Allows x) (P : Behaviour r X A) :
    score R P = 0 := by
  unfold score
  rw [filter_false_of_mem fun x _ hx => h ⟨x, hx⟩, sum_empty]

theorem exists_classical {N : X → Finset A} (hN : ∀ x, (N x).Nonempty) (R : Rule) :
    ∃ Q : Behaviour r X A, IsClassical N R Q := by
  refine ⟨common (Dist.pure fun x => (hN x).choose), isClassical_common R fun x b hb => ?_⟩
  rw [Dist.pr_pure] at hb
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hb
  exact hb ▸ (hN x).choose_spec

theorem sameOn_empty (μ ν : Dist (X → A)) : SameOn ∅ μ ν := fun k => by
  rw [μ.pr_eq_one fun f _ => by simp [Agree], ν.pr_eq_one fun f _ => by simp [Agree]]

/-! ## Proposition 1 -/

section Tree
variable {G : SimpleGraph X} (D : TreeDecomposition G)

theorem mem_parent_bag {i p k : D.Node}
    (hp : ∀ w : D.T.Walk i k, p ∈ w.support ∧ D.T.Adj i p ∧ depth D.T p < depth D.T i)
    {x : X} (hi : x ∈ D.bag i) (hk : x ∈ D.bag k) :
    x ∈ D.bag p ∧ depth D.T p < depth D.T i := by
  obtain ⟨w⟩ := D.connected x ⟨i, hi⟩ ⟨k, hk⟩
  have h := hp (w.map (SimpleGraph.Embedding.induce {i | x ∈ D.bag i}).toHom)
  refine ⟨?_, h.2.2⟩
  have h1 := h.1
  rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
  obtain ⟨q, -, hq⟩ := h1
  exact hq ▸ q.2

/-- Sets of nodes that contain every node of smaller depth. -/
def Lower (Q : Finset D.Node) : Prop := ∀ i ∈ Q, ∀ k, depth D.T k < depth D.T i → k ∈ Q

/-- Remove a deepest node. -/
theorem lower_induction {p : Finset D.Node → Prop} (h0 : p ∅)
    (step : ∀ (Q : Finset D.Node) (i q : D.Node), i ∉ Q →
      (∀ k ∈ Q, ∀ x, x ∈ D.bag i → x ∈ D.bag k → q ∈ Q ∧ x ∈ D.bag q) → p Q → p (insert i Q)) :
    ∀ Q, Lower D Q → p Q := by
  intro Q
  induction' hn : #Q with n ih generalizing Q
  · intro _; rw [card_eq_zero.1 hn]; exact h0
  · intro hQ
    have hne : Q.Nonempty := card_pos.1 (by omega)
    obtain ⟨i, hi, hmax⟩ := exists_max_image Q (depth D.T) hne
    obtain ⟨q, hq⟩ := exists_parent D.isTree.IsAcyclic i
    have hL : Lower D (Q.erase i) := by
      intro j hj k hk
      have hj' := mem_erase.1 hj
      refine mem_erase.2 ⟨?_, hQ j hj'.2 k hk⟩
      rintro rfl
      exact absurd (hmax j hj'.2) (not_le.2 hk)
    have := step (Q.erase i) i q (not_mem_erase i Q) (fun k hk x hxi hxk => by
      have hk' := mem_erase.1 hk
      have h := mem_parent_bag D (hq k hk'.1 (hmax k hk'.2)) hxi hxk
      exact ⟨mem_erase.2 ⟨fun e => by rw [e] at h; exact lt_irrefl _ h.2, hQ i hi q h.2⟩, h.1⟩)
      (ih _ (by rw [card_erase_of_mem hi, hn]; rfl) hL)
    rwa [insert_erase hi] at this

/-- Consistent distributions on the bags are the marginals of one distribution. -/
theorem glue_tree [Nonempty (X → A)] (ν : D.Node → Dist (X → A))
    (hν : ∀ i j, SameOn (D.bag i ∩ D.bag j) (ν i) (ν j)) :
    ∀ Q, Lower D Q → ∃ μ : Dist (X → A), ∀ i ∈ Q, SameOn (D.bag i) μ (ν i) := by
  refine lower_induction D ⟨Dist.pure (Classical.arbitrary _), by simp⟩ ?_
  rintro Q i q hi hq ⟨μ, hμ⟩
  let S := D.bag i ∩ Q.biUnion D.bag
  have hS : ∀ x ∈ S, q ∈ Q ∧ x ∈ D.bag q := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    obtain ⟨k, hk, hxk⟩ := mem_biUnion.1 h2
    exact hq k hk x h1 hxk
  have hSS : SameOn S μ (ν i) := by
    rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he]; exact sameOn_empty _ _
    · have hqQ := (hS x hx).1
      refine ((hμ q hqQ).mono fun y hy => (hS y hy).2).trans ((hν q i).mono fun y hy => ?_)
      exact mem_inter.2 ⟨(hS y hy).2, (mem_inter.1 hy).1⟩
  obtain ⟨ξ, h1, h2⟩ := glue μ (ν i) (inter_subset_left : S ⊆ D.bag i) hSS
  refine ⟨ξ, fun j hj => ?_⟩
  rcases mem_insert.1 hj with rfl | hj
  · exact h1
  · refine (h2 (D.bag j) fun x hx => ?_).trans (hμ j hj)
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨hx2, mem_biUnion.2 ⟨j, hj, hx1⟩⟩

/-- A set of vertices that pairwise share a bag lies in one bag. -/
theorem clique_bag : ∀ Q, Lower D Q → ∀ K : Finset X, K.Nonempty →
    (∀ x ∈ K, ∀ y ∈ K, ∃ i ∈ Q, x ∈ D.bag i ∧ y ∈ D.bag i) → ∃ i ∈ Q, K ⊆ D.bag i := by
  refine lower_induction D ?_ ?_
  · rintro K ⟨x, hx⟩ h
    obtain ⟨i, hi, -⟩ := h x hx x hx
    simp at hi
  · intro Q i q _ hq ih K hK h
    by_cases hKi : K ⊆ D.bag i
    · exact ⟨i, mem_insert_self _ _, hKi⟩
    obtain ⟨y, hy, hyi⟩ := not_subset.1 hKi
    -- every element of `K` already occurs in a bag of `Q`
    have hold : ∀ x ∈ K, ∃ k ∈ Q, x ∈ D.bag k := by
      intro x hx
      obtain ⟨k, hk, h1, h2⟩ := h x hx y hy
      rcases mem_insert.1 hk with rfl | hk
      · exact absurd h2 hyi
      · exact ⟨k, hk, h1⟩
    obtain ⟨j, hj, hKj⟩ := ih K hK fun x hx z hz => by
      obtain ⟨k, hk, h1, h2⟩ := h x hx z hz
      rcases mem_insert.1 hk with rfl | hk
      · obtain ⟨k1, hk1, hxk⟩ := hold x hx
        obtain ⟨k2, hk2, hzk⟩ := hold z hz
        have a1 := hq k1 hk1 x h1 hxk
        exact ⟨q, a1.1, a1.2, (hq k2 hk2 z h2 hzk).2⟩
      · exact ⟨k, hk, h1, h2⟩
    exact ⟨j, mem_insert_of_mem hj, hKj⟩

end Tree

/-- **Proposition 1**, for general tasks. -/
theorem no_gain_of_treewidth (hr : 1 ≤ r) {N : X → Finset A} (hN : ∀ x, (N x).Nonempty)
    (R : Rule) (htw : TreewidthLE (intersectionGraph N) (r - 1)) {P : Behaviour r X A}
    (hP : IsNoSignalling N R P) :
    ∃ Q : Behaviour r X A, IsClassical N R Q ∧ score R P ≤ score R Q := by
  haveI : NeZero r := ⟨by omega⟩
  by_cases hex : ∃ x : Fin r → X, R.Allows x
  swap
  · obtain ⟨Q, hQ⟩ := exists_classical (r := r) hN R
    exact ⟨Q, hQ, by rw [score_eq_zero hex, score_eq_zero hex]⟩
  obtain ⟨D, hD⟩ := htw
  haveI := D.fintype
  haveI : Nonempty (X → A) := ⟨fun x => (hN x).choose⟩
  have hP' := hP.symz
  have hs := symz_perm P
  -- one allowed tuple for every bag
  choose y hy hyB using fun i => exists_allowed (R := R) hex (D.bag i) (by have := hD i; omega)
  let ν : D.Node → Dist (X → A) := fun i => loc hP' (y i) (hy i)
  have hν : ∀ i j, SameOn (D.bag i ∩ D.bag j) (ν i) (ν j) := fun i j =>
    loc_same hP' hs _ _ (fun s h => hyB i s (mem_inter.1 h).1)
      (fun s h => hyB j s (mem_inter.1 h).2)
  have hU : Lower D univ := fun _ _ _ _ => mem_univ _
  obtain ⟨μ, hμ⟩ := glue_tree D ν hν univ hU
  refine ⟨common μ, isClassical_common R fun x b hb => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := D.vertex_mem x
    rw [(hμ i (mem_univ i)).pr_eq fun f g hfg => by rw [hfg x hi]] at hb
    exact loc_legal hP' (hy i) (hyB i x hi) hb
  · rw [← score_symz]
    refine sum_le_sum fun x hx => sum_le_sum fun a _ => ?_
    have hx := (mem_filter.1 hx).2
    by_cases h0 : symz P x (fun _ => a) = 0
    · rw [h0]; exact Dist.pr_nonneg _ _
    have hleg := hP'.legal x hx _ h0
    -- the starts form a clique, so they lie in one bag
    obtain ⟨i, -, hi⟩ := clique_bag D univ hU (univ.image x)
      ⟨x 0, mem_image_of_mem _ (mem_univ _)⟩ fun s hs t ht => by
        obtain ⟨j, -, rfl⟩ := mem_image.1 hs
        obtain ⟨k, -, rfl⟩ := mem_image.1 ht
        by_cases hjk : x j = x k
        · obtain ⟨i, hi⟩ := D.vertex_mem (x j)
          exact ⟨i, mem_univ _, hi, hjk ▸ hi⟩
        · obtain ⟨i, hi⟩ := D.edge_mem (x j) (x k)
            ⟨hjk, a, mem_inter.2 ⟨hleg j, hleg k⟩⟩
          exact ⟨i, mem_univ _, hi⟩
    rw [common_const]
    refine (le_loc hP' hx a).trans (le_of_eq ?_)
    refine (loc_same hP' hs hx (hy i) (fun s h => ?_) (fun s h => hyB i s (hi h)) _).trans
      (((hμ i (mem_univ i)).mono hi) _).symm
    obtain ⟨j, -, rfl⟩ := mem_image.1 h
    exact ⟨j, rfl⟩

/-! ## Proposition 2 -/

/-- Redraw the coordinate `x0` of a random function. -/
noncomputable def redraw (μ : Dist (X → A)) (x0 : X) (κ : (X → A) → Dist A) : Dist (X → A) :=
  μ.bind fun f => (κ f).map fun b => Function.update f x0 b

theorem pr_redraw (μ : Dist (X → A)) (x0 : X) (κ : (X → A) → Dist A) (p : (X → A) → Prop) :
    (redraw μ x0 κ).pr p = ∑ f, μ.w f * (κ f).pr fun b => p (Function.update f x0 b) := by
  unfold redraw
  rw [Dist.pr_bind]
  exact sum_congr rfl fun f _ => by rw [Dist.pr_map]

/-- Random moves with given distributions `p x` for which the events `f x = a` are nested. -/
theorem exists_nested [Nonempty (X → A)] (p : X → Dist A) (a : A) (D : Finset X) :
    ∃ J : Dist (X → A), (∀ x ∈ D, ∀ b, J.pr (fun f => f x = b) = (p x).w b) ∧
      ∀ T ⊆ D, T.Nonempty → ∀ c, (∀ x ∈ T, c ≤ (p x).w a) →
        c ≤ J.pr (Agree T fun _ => a) := by
  refine Finset.induction_on_min_value (fun x => (p x).w a) D
    ⟨Dist.pure (Classical.arbitrary _), by simp, fun T hT hne => ?_⟩ ?_
  · exact absurd (subset_empty.1 hT) hne.ne_empty
  rintro x0 s hx0 hmin ⟨J, hJ1, hJ2⟩
  set q := (p x0).w a with hq
  let E : (X → A) → Prop := Agree s fun _ => a
  set e := J.pr E with he
  have hq0 : 0 ≤ q := (p x0).nonneg a
  have hqe : q ≤ e := by
    rcases s.eq_empty_or_nonempty with h | h
    · have : e = 1 := J.pr_eq_one fun f _ => by simp [E, h, Agree]
      rw [this, hq, ← (p x0).pr_eq a]; exact (p x0).pr_le_one _
    · exact hJ2 s subset_rfl h q hmin
  -- the distribution of the move from `x0` when it is not `a`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Dist A, ∀ b, q * (if b = a then 1 else 0) + (1 - q) * ρ.w b =
      (p x0).w b := by
    by_cases h1 : (p x0).pr (fun b => b ≠ a) = 0
    · refine ⟨p x0, fun b => ?_⟩
      have hsum : (p x0).pr (fun b => b = a) + (p x0).pr (fun b => b ≠ a) = 1 := by
        rw [← (p x0).total]; unfold Dist.pr
        rw [← sum_add_distrib]
        exact sum_congr rfl fun b _ => by by_cases h : b = a <;> simp [h]
      rw [(p x0).pr_eq, h1, add_zero] at hsum
      have hq1 : q = 1 := hsum
      rw [hq1]
      by_cases h : b = a
      · simp [h, hsum]
      · have := (p x0).w_le_pr (p := fun b => b ≠ a) h
        rw [h1] at this
        simp [h, le_antisymm this ((p x0).nonneg b)]
    · refine ⟨(p x0).cond _ h1, fun b => ?_⟩
      have hsum : q + (p x0).pr (fun b => b ≠ a) = 1 := by
        rw [hq, ← (p x0).pr_eq a, ← (p x0).total]; unfold Dist.pr
        rw [← sum_add_distrib]
        exact sum_congr rfl fun b _ => by by_cases h : b = a <;> simp [h]
      have h2 : 1 - q = (p x0).pr (fun b => b ≠ a) := by linarith
      rw [h2]
      unfold Dist.cond
      dsimp only
      rw [mul_div_cancel₀ _ h1]
      by_cases h : b = a <;> simp [h, hq]
  -- choose `a` with probability `t f`
  let t : (X → A) → ℝ := fun f => if E f then q / e else 0
  have ht0 : ∀ f, 0 ≤ t f := fun f => by
    dsimp only [t]; split_ifs; exacts [div_nonneg hq0 (hq0.trans hqe), le_rfl]
  have ht1 : ∀ f, t f ≤ 1 := fun f => by
    dsimp only [t]; split_ifs
    · exact div_le_one_of_le₀ hqe (hq0.trans hqe)
    · exact zero_le_one
  have hEt : ∑ f, J.w f * t f = q := by
    have : ∀ f, J.w f * t f = (if E f then J.w f else 0) * (q / e) := fun f => by
      dsimp only [t]; split_ifs <;> simp
    rw [sum_congr rfl fun f _ => this f, ← sum_mul]
    change e * (q / e) = q
    rcases eq_or_ne e 0 with h | h
    · have : q = 0 := le_antisymm (h ▸ hqe) hq0
      rw [this]; simp
    · field_simp
  let κ : (X → A) → Dist A := fun f =>
    { w := fun b => t f * (if b = a then 1 else 0) + (1 - t f) * ρ.w b
      nonneg := fun b => add_nonneg (mul_nonneg (ht0 f) (by split_ifs <;> norm_num))
        (mul_nonneg (by linarith [ht1 f]) (ρ.nonneg b))
      total := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ρ.total]
        simp }
  refine ⟨redraw J x0 κ, fun x hx b => ?_, fun T hT hne c hc => ?_⟩
  · rw [pr_redraw]
    rcases mem_insert.1 hx with rfl | hxs
    · simp only [Function.update_self]
      have : ∀ f, J.w f * (κ f).pr (fun b' => b' = b) =
          J.w f * t f * ((if b = a then 1 else 0) - ρ.w b) + J.w f * ρ.w b := fun f => by
        rw [Dist.pr_eq]; dsimp only [κ]; ring
      rw [sum_congr rfl fun f _ => this f, sum_add_distrib, ← sum_mul, ← sum_mul, hEt, J.total,
        ← hρ b]
      ring
    · have hne : x ≠ x0 := fun h => hx0 (h ▸ hxs)
      rw [← hJ1 x hxs b]
      refine sum_congr rfl fun f _ => ?_
      simp only [Function.update_of_ne hne]
      by_cases h : f x = b
      · simp [h, Dist.pr_true]
      · simp [h, Dist.pr]
  · by_cases hx0T : x0 ∈ T
    · -- the event contains the case in which `a` was chosen on purpose
      refine (hc x0 hx0T).trans ?_
      rw [pr_redraw]
      change q ≤ _
      rw [← hEt]
      refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (J.nonneg f)
      by_cases hE : E f
      · refine le_trans ?_ ((κ f).w_le_pr (o := a) fun x hx => ?_)
        · dsimp only [κ]
          have := mul_nonneg (sub_nonneg.2 (ht1 f)) (ρ.nonneg a)
          simp; linarith
        · by_cases h : x = x0
          · subst h; simp
          · rw [Function.update_of_ne h]
            exact hE x ((mem_insert.1 (hT hx)).resolve_left h)
      · have : t f = 0 := by dsimp only [t]; rw [if_neg hE]
        rw [this]; exact Dist.pr_nonneg _ _
    · have hTs : T ⊆ s := fun x hx =>
        (mem_insert.1 (hT hx)).resolve_left fun h => hx0T (h ▸ hx)
      refine (hJ2 T hTs hne c hc).trans (le_of_eq ?_)
      rw [pr_redraw]
      refine sum_congr rfl fun f _ => ?_
      have : ∀ b, Agree T (fun _ => a) (Function.update f x0 b) ↔ Agree T (fun _ => a) f :=
        fun b => forall₂_congr fun x hx => by
          rw [Function.update_of_ne fun h : x = x0 => hx0T (h ▸ hx)]
      simp only [this]
      split_ifs with h
      · simp [h, Dist.pr_true]
      · simp [h, Dist.pr]

/-- In every nonempty set `Q` of destinations there is one that shares at most one start with
the others. -/
def LeafCondition (N : X → Finset A) : Prop :=
  ∀ Q : Finset A, Q.Nonempty → ∃ a ∈ Q, ∀ a' ∈ Q, a' ≠ a → ∀ a'' ∈ Q, a'' ≠ a →
    ∀ x y, a ∈ N x → a' ∈ N x → a ∈ N y → a'' ∈ N y → x = y

theorem sameOn_singleton {x : X} {μ ν : Dist (X → A)}
    (h : ∀ b, μ.pr (fun f => f x = b) = ν.pr (fun f => f x = b)) : SameOn {x} μ ν := fun k => by
  have e : ∀ ξ : Dist (X → A), ξ.pr (Agree {x} k) = ξ.pr fun f => f x = k x := fun ξ =>
    ξ.pr_congr fun f _ => by simp [Agree]
  rw [e, e, h]

/-- Glue one distribution for every destination. -/
theorem glue_leaf [Nonempty (X → A)] {N : X → Finset A} (hN : LeafCondition N) (p : X → Dist A)
    (J : A → Dist (X → A))
    (hJ : ∀ a x, a ∈ N x → ∀ b, (J a).pr (fun f => f x = b) = (p x).w b) :
    ∀ Q : Finset A, ∃ μ : Dist (X → A), ∀ a ∈ Q,
      SameOn (univ.filter fun x => a ∈ N x) μ (J a) := by
  intro Q
  induction' hn : #Q with n ih generalizing Q
  · rw [card_eq_zero.1 hn]; exact ⟨Dist.pure (Classical.arbitrary _), by simp⟩
  obtain ⟨a, ha, hleaf⟩ := hN Q (card_pos.1 (by omega))
  obtain ⟨μ, hμ⟩ := ih (Q.erase a) (by rw [card_erase_of_mem ha, hn]; rfl)
  let Da : A → Finset X := fun a => univ.filter fun x => a ∈ N x
  let S := Da a ∩ (Q.erase a).biUnion Da
  have hS : SameOn S μ (J a) := by
    rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he]; exact sameOn_empty _ _
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    obtain ⟨a', ha', hxa'⟩ := mem_biUnion.1 h2
    have hSx : S ⊆ {x} := by
      intro y hy
      obtain ⟨h3, h4⟩ := mem_inter.1 hy
      obtain ⟨a'', ha'', hya''⟩ := mem_biUnion.1 h4
      simp only [Da, mem_filter, mem_univ, true_and] at h1 h3 hxa' hya''
      rw [mem_singleton]
      exact (hleaf a' (mem_erase.1 ha').2 (mem_erase.1 ha').1 a'' (mem_erase.1 ha'').2
        (mem_erase.1 ha'').1 x y h1 hxa' h3 hya'').symm
    refine SameOn.mono (((hμ a' ha').mono (singleton_subset_iff.2 hxa')).trans
      (sameOn_singleton fun b => ?_)) hSx
    simp only [Da, mem_filter, mem_univ, true_and] at h1 hxa'
    rw [hJ a' x hxa', hJ a x h1]
  obtain ⟨ξ, h1, h2⟩ := glue μ (J a) (inter_subset_left : S ⊆ Da a) hS
  refine ⟨ξ, fun b hb => ?_⟩
  by_cases hba : b = a
  · subst hba; exact h1
  · have hb' : b ∈ Q.erase a := mem_erase.2 ⟨hba, hb⟩
    refine (h2 (Da b) fun x hx => ?_).trans (hμ b hb')
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨hx2, mem_biUnion.2 ⟨b, hb', hx1⟩⟩

/-- The core of Proposition 2. -/
theorem no_gain_of_leaf (hr : 1 ≤ r) {N : X → Finset A} (hN : ∀ x, (N x).Nonempty)
    (R : Rule) (hleaf : LeafCondition N) {P : Behaviour r X A} (hP : IsNoSignalling N R P) :
    ∃ Q : Behaviour r X A, IsClassical N R Q ∧ score R P ≤ score R Q := by
  haveI : NeZero r := ⟨by omega⟩
  by_cases hex : ∃ x : Fin r → X, R.Allows x
  swap
  · obtain ⟨Q, hQ⟩ := exists_classical (r := r) hN R
    exact ⟨Q, hQ, by rw [score_eq_zero hex, score_eq_zero hex]⟩
  haveI : Nonempty (X → A) := ⟨fun x => (hN x).choose⟩
  have hP' := hP.symz
  have hs := symz_perm P
  choose y hy hyB using fun x : X => exists_allowed (R := R) hex {x} (by simpa using hr)
  have hyx : ∀ x, ∃ i, y x i = x := fun x => hyB x x (mem_singleton_self x)
  -- the distribution of the move of one agent who starts at `x`
  let p : X → Dist A := fun x => (loc hP' (y x) (hy x)).map fun f => f x
  have hp : ∀ x b, (p x).w b = (loc hP' (y x) (hy x)).pr fun f => f x = b := fun x b => by
    rw [← (p x).pr_eq, Dist.pr_map]
  choose J hJ1 hJ2 using fun a => exists_nested p a (univ.filter fun x => a ∈ N x)
  obtain ⟨μ, hμ⟩ := glue_leaf hleaf p J (fun a x hx => hJ1 a x (by simpa using hx)) univ
  refine ⟨common μ, isClassical_common R fun x b hb => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hN x
    have hxa : x ∈ univ.filter fun x => a ∈ N x := by simpa using ha
    rw [(hμ a (mem_univ a)).pr_eq fun f g hfg => by rw [hfg x hxa], hJ1 a x hxa, hp] at hb
    exact loc_legal hP' (hy x) (hyx x) hb
  · rw [← score_symz]
    refine sum_le_sum fun x hx => sum_le_sum fun a _ => ?_
    have hx := (mem_filter.1 hx).2
    by_cases h0 : symz P x (fun _ => a) = 0
    · rw [h0]; exact Dist.pr_nonneg _ _
    have hleg := hP'.legal x hx _ h0
    have hsub : univ.image x ⊆ univ.filter fun x => a ∈ N x := by
      intro s hs
      obtain ⟨j, -, rfl⟩ := mem_image.1 hs
      simpa using hleg j
    rw [common_const, ((hμ a (mem_univ a)).mono hsub) _]
    refine hJ2 a _ hsub ⟨x 0, mem_image_of_mem _ (mem_univ _)⟩ _ fun s hs' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hs'
    refine (le_loc hP' hx a).trans ?_
    rw [hp]
    have h1 : SameOn {x j} (loc hP' x hx) (loc hP' (y (x j)) (hy (x j))) :=
      loc_same hP' hs _ _ (fun s h => ⟨j, (mem_singleton.1 h).symm⟩)
        (fun s h => by rw [mem_singleton.1 h]; exact hyx _)
    rw [← h1.pr_eq fun f g hfg => by rw [hfg (x j) (mem_singleton_self _)]]
    exact Dist.pr_mono _ fun f _ hf => hf (x j) hs'

/-- **Proposition 2**, for general tasks. -/
theorem no_gain_of_acyclic (hr : 1 ≤ r) {N : X → Finset A} (hN : ∀ x, (N x).Nonempty)
    (R : Rule) (hac : (moveGraph N).IsAcyclic) {P : Behaviour r X A}
    (hP : IsNoSignalling N R P) :
    ∃ Q : Behaviour r X A, IsClassical N R Q ∧ score R P ≤ score R Q := by
  refine no_gain_of_leaf hr hN R (fun Q hQ => ?_) hP
  obtain ⟨a, ha, hmax⟩ := exists_max_image Q (fun a => depth (moveGraph N) (.inr a)) hQ
  obtain ⟨p, hp⟩ := exists_parent hac (.inr a)
  refine ⟨a, ha, fun a' ha' hne a'' ha'' hne' x y h1 h2 h3 h4 => ?_⟩
  have key : ∀ b ∈ Q, b ≠ a → ∀ z, a ∈ N z → b ∈ N z → p = .inl z := by
    intro b hb hba z hz hbz
    have e1 : (moveGraph N).Adj (.inr a) (.inl z) := hz
    have e2 : (moveGraph N).Adj (.inl z) (.inr b) := hbz
    have := hp (.inr b) (by simpa using hba) (hmax b hb) (.cons e1 (.cons e2 .nil))
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at this
    obtain ⟨h | h | h, hadj, -⟩ := this
    · rw [h] at hadj; exact absurd hadj (by simp [moveGraph])
    · exact h
    · rw [h] at hadj; exact absurd hadj (by simp [moveGraph])
  simpa using (key a' ha' hne x h1 h2).symm.trans (key a'' ha'' hne' y h3 h4)

end Rendezvous
