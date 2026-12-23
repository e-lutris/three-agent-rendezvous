import Rendezvous.NoGain
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Cycles, paths and trees (Corollary 2 and the remark on trees)
-/

open Finset

namespace Rendezvous

/-! ## Path decompositions -/

theorem pathGraph_acyclic (m : ℕ) : (SimpleGraph.pathGraph m).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  -- an edge `u, u + 1` separates the vertices up to `u` from the others
  have main : ∀ u v : Fin m, u.val + 1 = v.val →
      ¬ (SimpleGraph.pathGraph m \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable u v := by
    rintro u v huv ⟨w⟩
    have : ∀ {a b : Fin m},
        (SimpleGraph.pathGraph m \ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b →
          a.val ≤ u.val → b.val ≤ u.val := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a a' b h _ ih =>
        intro ha
        refine ih ?_
        rw [SimpleGraph.sdiff_adj, SimpleGraph.pathGraph_adj] at h
        by_contra hc
        refine h.2 ?_
        have h1 : a = u := Fin.ext (by omega)
        have h2 : a' = v := Fin.ext (by omega)
        rw [SimpleGraph.fromEdgeSet_adj, h1, h2]
        exact ⟨rfl, fun e => by rw [e] at huv; omega⟩
    have := this w le_rfl
    omega
  intro u v h
  rw [SimpleGraph.isBridge_iff]
  refine ⟨h, ?_⟩
  rcases SimpleGraph.pathGraph_adj.1 h with h | h
  · exact main u v h
  · intro hr
    rw [Sym2.eq_swap] at hr
    exact main v u h hr.symm

theorem pathGraph_preconnected_of_convex {m : ℕ} (S : Set (Fin m))
    (hS : ∀ i j l : Fin m, i ≤ j → j ≤ l → i ∈ S → l ∈ S → j ∈ S) :
    ((SimpleGraph.pathGraph m).induce S).Preconnected := by
  have main : ∀ n : ℕ, ∀ i l : S, l.1.val = i.1.val + n →
      ((SimpleGraph.pathGraph m).induce S).Reachable i l := by
    intro n
    induction n with
    | zero => intro i l h; rw [show i = l from Subtype.ext (Fin.ext (by omega))]
    | succ n ih =>
      intro i l h
      have hj : i.1.val + n < m := by have := l.1.2; omega
      let j : Fin m := ⟨i.1.val + n, hj⟩
      have hjS : j ∈ S := hS i.1 j l.1 (Fin.le_def.2 (by simp [j]))
        (Fin.le_def.2 (by simp only [j]; omega)) i.2 l.2
      refine (ih i ⟨j, hjS⟩ rfl).trans (SimpleGraph.Adj.reachable ?_)
      change (SimpleGraph.pathGraph m).Adj j l.1
      rw [SimpleGraph.pathGraph_adj]
      left; simp only [j]; omega
  intro i l
  rcases le_total i.1.val l.1.val with h | h
  · exact main _ i l (Nat.add_sub_of_le h).symm
  · exact (main _ l i (Nat.add_sub_of_le h).symm).symm

/-- A sequence of bags is a tree decomposition along a path. -/
theorem treewidthLE_of_sequence {X : Type*} {G : SimpleGraph X} {k : ℕ} (m : ℕ)
    (bag : Fin (m + 1) → Finset X) (hcard : ∀ i, #(bag i) ≤ k + 1)
    (hv : ∀ x, ∃ i, x ∈ bag i) (he : ∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)
    (hconv : ∀ x, ∀ i j l, i ≤ j → j ≤ l → x ∈ bag i → x ∈ bag l → x ∈ bag j) :
    TreewidthLE G k :=
  ⟨{ Node := Fin (m + 1)
     T := SimpleGraph.pathGraph (m + 1)
     isTree := ⟨SimpleGraph.pathGraph_connected m, pathGraph_acyclic _⟩
     bag := bag
     vertex_mem := hv
     edge_mem := he
     connected := fun x => pathGraph_preconnected_of_convex _ (hconv x) }, hcard⟩

theorem TreewidthLE.mono {X : Type*} {G : SimpleGraph X} {k l : ℕ} (h : TreewidthLE G k)
    (hkl : k ≤ l) : TreewidthLE G l := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, fun i => (hD i).trans (by omega)⟩

/-! ## Paths with loops at any set of vertices -/

theorem treewidth_path {n : ℕ} (M : RMap (Fin n))
    (hM : ∀ u v : Fin n, u ≠ v → (v ∈ M.N u ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val)) :
    TreewidthLE (intersectionGraph M.N) 2 := by
  have hstep : ∀ u v : Fin n, v ∈ M.N u → v.val ≤ u.val + 1 ∧ u.val ≤ v.val + 1 := by
    intro u v h
    by_cases huv : u = v
    · subst huv; omega
    · have := (hM u v huv).1 h; omega
  refine treewidthLE_of_sequence n
    (fun i => univ.filter fun v : Fin n => i.val ≤ v.val ∧ v.val ≤ i.val + 2)
    (fun i => ?_) (fun x => ?_) (fun x y h => ?_) fun x i j l hij hjl h1 h2 => ?_
  · have : (univ.filter fun v : Fin n => i.val ≤ v.val ∧ v.val ≤ i.val + 2).image Fin.val ⊆
        {i.val, i.val + 1, i.val + 2} := by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ht
      have := (mem_filter.1 hv).2
      simp only [mem_insert, mem_singleton]; omega
    rw [← card_image_of_injective _ Fin.val_injective]
    exact (card_le_card this).trans card_le_three
  · exact ⟨⟨x.val, by omega⟩, by simp⟩
  · obtain ⟨-, w, hw⟩ := h
    have h1 := hstep x w (mem_inter.1 hw).1
    have h2 := hstep y w (mem_inter.1 hw).2
    refine ⟨⟨min x.val y.val, by omega⟩, ?_, ?_⟩ <;> simp <;> omega
  · simp only [mem_filter, mem_univ, true_and] at h1 h2 ⊢
    have := Fin.le_def.1 hij
    have := Fin.le_def.1 hjl
    omega

/-! ## Cycles without loops -/

theorem cycle_adj_cases {n : ℕ} (u v : Fin n) (h : (SimpleGraph.cycleGraph n).Adj u v) :
    u.val = v.val + 1 ∨ v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n) ∨
      (v.val = 0 ∧ u.val + 1 = n) := by
  have key : ∀ a b : Fin n, (a - b).val = 1 → a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) := by
    intro a b hab
    have ha := a.2
    have hb := b.2
    rw [Fin.sub_def] at hab
    dsimp only at hab
    by_cases hle : b.val ≤ a.val
    · have : n - b.val + a.val = (a.val - b.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hab
      omega
  rcases SimpleGraph.cycleGraph_adj'.1 h with h | h
  · have := key u v h; omega
  · have := key v u h; omega

/-- The vertices of a cycle in the order 0, 2, 4, ..., 1, 3, 5, ... -/
def zigzag (n j : ℕ) : ℕ := if j < (n + 1) / 2 then 2 * j else 2 * (j - (n + 1) / 2) + 1

/-- The vertex that closes the cycle to which the `j`-th edge belongs. -/
def hub (n j : ℕ) : ℕ := if n % 2 = 0 ∧ n / 2 ≤ j then 1 else 0

theorem eq_zigzag {n j v : ℕ} (hv : v < n) (_hj : j < n) :
    v = zigzag n j ↔ v % 2 = 0 ∧ j = v / 2 ∨ v % 2 = 1 ∧ j = (n + 1) / 2 + v / 2 := by
  unfold zigzag; split_ifs <;> omega

theorem eq_hub {n j v : ℕ} : v = hub n j ↔
    v = 1 ∧ n % 2 = 0 ∧ n / 2 ≤ j ∨ v = 0 ∧ (n % 2 = 1 ∨ j < n / 2) := by
  unfold hub; split_ifs <;> omega

/-- The bags that contain a given vertex are consecutive. -/
theorem zigzag_convex {n v i j l : ℕ} (hv : v < n) (hij : i ≤ j) (hjl : j ≤ l) (hl : l + 1 < n)
    (h1 : v = zigzag n i ∨ v = zigzag n (i + 1) ∨ v = hub n i)
    (h2 : v = zigzag n l ∨ v = zigzag n (l + 1) ∨ v = hub n l) :
    v = zigzag n j ∨ v = zigzag n (j + 1) ∨ v = hub n j := by
  rw [eq_zigzag hv (by omega), eq_zigzag hv (by omega), eq_hub] at h1 h2 ⊢
  -- the place of `v` in the zigzag order
  obtain ⟨p, hp⟩ : ∃ p, p = if v % 2 = 0 then v / 2 else (n + 1) / 2 + v / 2 := ⟨_, rfl⟩
  have e : ∀ k, (v % 2 = 0 ∧ k = v / 2 ∨ v % 2 = 1 ∧ k = (n + 1) / 2 + v / 2) ↔ k = p := by
    intro k; rw [hp]; split_ifs <;> omega
  rw [e, e] at h1 h2 ⊢
  by_cases h3 : v = 0
  · have : p = 0 := by rw [hp, h3]; rfl
    omega
  by_cases h4 : v = 1
  · have : p = (n + 1) / 2 := by rw [hp, h4]; rfl
    omega
  omega

theorem treewidth_cycle {n : ℕ} (hn : 3 ≤ n) (M : RMap (Fin n))
    (hM : ∀ u v, v ∈ M.N u ↔ (SimpleGraph.cycleGraph n).Adj u v) :
    TreewidthLE (intersectionGraph M.N) 2 := by
  let bag : Fin (n - 2 + 1) → Finset (Fin n) := fun j => univ.filter fun v =>
    v.val = zigzag n j ∨ v.val = zigzag n (j + 1) ∨ v.val = hub n j
  have mem : ∀ j v, v ∈ bag j ↔
      v.val = zigzag n j ∨ v.val = zigzag n (j + 1) ∨ v.val = hub n j := fun j v => by
    simp [bag]
  refine treewidthLE_of_sequence (n - 2) bag (fun i => ?_) (fun x => ?_) (fun x y h => ?_)
    fun x i j l hij hjl h1 h2 => ?_
  · have : (bag i).image Fin.val ⊆ {zigzag n i, zigzag n (i + 1), hub n i} := by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ht
      have := (mem i v).1 hv
      simp only [mem_insert, mem_singleton]; omega
    rw [← card_image_of_injective _ Fin.val_injective]
    exact (card_le_card this).trans card_le_three
  · -- every vertex occurs
    have hx := x.2
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h
    · refine ⟨⟨min (x.val / 2) (n - 2), by omega⟩, (mem _ _).2 ?_⟩
      simp only [zigzag, hub]; split_ifs <;> omega
    · refine ⟨⟨(n + 1) / 2 + x.val / 2 - 1, by omega⟩, (mem _ _).2 ?_⟩
      simp only [zigzag, hub]; split_ifs <;> omega
  · -- every edge occurs
    obtain ⟨hne, w, hw⟩ := h
    have hx := x.2
    have hy := y.2
    have hw' := w.2
    have hne' : x.val ≠ y.val := fun e => hne (Fin.ext e)
    have h1 := cycle_adj_cases x w ((hM x w).1 (mem_inter.1 hw).1)
    have h2 := cycle_adj_cases y w ((hM y w).1 (mem_inter.1 hw).2)
    have hxy : x.val = y.val + 2 ∨ y.val = x.val + 2 ∨ x.val + n = y.val + 2 ∨
        y.val + n = x.val + 2 := by omega
    have main : ∀ a b : Fin n, a.val + 2 = b.val ∨ (a.val + 2 = b.val + n) →
        ∃ i, a ∈ bag i ∧ b ∈ bag i := by
      intro a b hab
      have ha := a.2
      have hb := b.2
      rcases hab with hab | hab
      · rcases Nat.mod_two_eq_zero_or_one a.val with h | h
        · refine ⟨⟨a.val / 2, by omega⟩, (mem _ _).2 ?_, (mem _ _).2 ?_⟩ <;>
            simp only [zigzag, hub] <;> split_ifs <;> omega
        · refine ⟨⟨(n + 1) / 2 + a.val / 2, by omega⟩, (mem _ _).2 ?_, (mem _ _).2 ?_⟩ <;>
            simp only [zigzag, hub] <;> split_ifs <;> omega
      · rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
        · -- the edges `n - 2, 0` and `n - 1, 1`
          rcases Nat.mod_two_eq_zero_or_one a.val with h | h
          · refine ⟨⟨n / 2 - 2, by omega⟩, (mem _ _).2 ?_, (mem _ _).2 ?_⟩ <;>
              simp only [zigzag, hub] <;> split_ifs <;> omega
          · refine ⟨⟨n - 2, by omega⟩, (mem _ _).2 ?_, (mem _ _).2 ?_⟩ <;>
              simp only [zigzag, hub] <;> split_ifs <;> omega
        · rcases Nat.mod_two_eq_zero_or_one a.val with h | h
          · refine ⟨⟨(n + 1) / 2 - 1, by omega⟩, (mem _ _).2 ?_, (mem _ _).2 ?_⟩ <;>
              simp only [zigzag, hub] <;> split_ifs <;> omega
          · refine ⟨⟨n - 2, by omega⟩, (mem _ _).2 ?_, (mem _ _).2 ?_⟩ <;>
              simp only [zigzag, hub] <;> split_ifs <;> omega
    rcases hxy with h | h | h | h
    · obtain ⟨i, h1, h2⟩ := main y x (by omega); exact ⟨i, h2, h1⟩
    · exact main x y (by omega)
    · obtain ⟨i, h1, h2⟩ := main y x (by omega); exact ⟨i, h2, h1⟩
    · exact main x y (by omega)
  · rw [mem] at h1 h2 ⊢
    exact zigzag_convex x.2 (Fin.le_def.1 hij) (Fin.le_def.1 hjl) (by have := l.2; omega) h1 h2

/-! ## Trees without loops -/

theorem leafCondition_of_acyclic {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsAcyclic) (N : V → Finset V) (hN : ∀ u v, v ∈ N u ↔ T.Adj u v) :
    LeafCondition N := by
  intro Q hQ
  obtain ⟨a, ha, hmax⟩ := exists_max_image Q (depth T) hQ
  obtain ⟨p, hp⟩ := exists_parent hT a
  have key : ∀ b ∈ Q, b ≠ a → ∀ z, a ∈ N z → b ∈ N z → p = z := by
    intro b hb hba z hz hbz
    have e1 : T.Adj a z := ((hN z a).1 hz).symm
    have e2 : T.Adj z b := (hN z b).1 hbz
    obtain ⟨h1, hadj, hlt⟩ := hp b hba (hmax b hb) (.cons e1 (.cons e2 .nil))
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h
    · exact absurd h (fun h => by rw [h] at hadj; exact T.loopless _ hadj)
    · exact h
    · -- `a`, `z`, `b` would form a triangle
      exfalso
      rw [h] at hadj hlt
      by_cases hz' : depth T z ≤ depth T a
      · have := (hp z e1.ne' hz' (.cons e1 .nil)).1
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at this
        rw [h] at this
        rcases this with h | h
        · exact hba h
        · exact e2.ne' h
      · obtain ⟨q, hq⟩ := exists_parent hT z
        have q1 := hq a e1.ne (by omega) (.cons e1.symm .nil)
        have q2 := hq b e2.ne' (by omega) (.cons e2 .nil)
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at q1 q2
        have hqz : q ≠ z := fun e => by rw [e] at q1; exact T.loopless _ q1.2.1
        exact hba ((q2.1.resolve_left hqz).symm.trans (q1.1.resolve_left hqz))
  exact ⟨a, ha, fun a' h1 h2 a'' h3 h4 x y h5 h6 h7 h8 =>
    (key a' h1 h2 x h5 h6).symm.trans (key a'' h3 h4 y h7 h8)⟩

end Rendezvous
