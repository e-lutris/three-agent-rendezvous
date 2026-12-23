import Rendezvous.CaseCheck
import Rendezvous.OneClassical

/-!
# One classical agent on `M7`

Bounds for three agents on `M7` when some agent is classical, for uniformly random starts and
for the biased starts.
-/

open Finset
open scoped BigOperators

namespace Rendezvous.Fano

/-- The starting triples and destinations of a win: agent 3 starts at `z` and moves to
destination number `k`, and the other two agents have the other two starts in one of the two
orders. -/
def wins : Fin 7 × Fin 3 × Bool → (Fin 3 → Fin 7) × Fin 7
  | (z, k, true) => (![(others z k).1, (others z k).2, z], dest z k)
  | (z, k, false) => (![(others z k).2, (others z k).1, z], dest z k)

theorem wins_injective : Function.Injective wins := by decide +kernel

theorem wins_distinct : ∀ q, Function.Injective (wins q).1 := by decide

theorem wins_spec : ∀ x : Fin 3 → Fin 7, Function.Injective x → ∀ a, a ∈ M7.N (x 0) →
    a ∈ M7.N (x 1) → a ∈ M7.N (x 2) → (x, a) ∈ univ.image wins := by decide +kernel

theorem mem_wins {x : Fin 3 → Fin 7} {a : Fin 7} (h : (x, a) ∈ univ.image wins) :
    Function.Injective x := by
  obtain ⟨t, -, ht⟩ := mem_image.1 h
  have := wins_distinct t
  rw [ht] at this; exact this

theorem weightedScore_eq {v : Fin 7 → ℕ} {P : Behaviour 3 (Fin 7) (Fin 7)}
    {p : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ} {m : Fin 7 → Fin 7 → ℝ}
    (hm : ∀ z c, c ∉ M7.N z → m z c = 0)
    (hp : ∀ x y a b, a ∉ M7.N x ∨ b ∉ M7.N y → p x y a b = 0)
    (hP : ∀ x a, P x a = p (x 0) (x 1) (a 0) (a 1) * m (x 2) (a 2)) :
    weightedScore v P = ∑ z, ∑ k, term v p z k * m z (dest z k) := by
  unfold weightedScore
  rw [← sum_product']
  have h' : ∑ q ∈ univ.image wins, (v q.2 : ℝ) * P q.1 (fun _ => q.2) =
      ∑ t, (v (wins t).2 : ℝ) * P (wins t).1 fun _ => (wins t).2 :=
    sum_image fun a _ b _ h => wins_injective h
  have hw := @mem_wins
  have hs := wins_spec
  generalize univ.image wins = W at h' hw hs
  have hF : ∀ x, x ∈ (univ.filter fun x : Fin 3 → Fin 7 => Function.Injective x) ↔
      Function.Injective x := fun x => by simp only [mem_filter, mem_univ, true_and]
  generalize (univ.filter fun x : Fin 3 → Fin 7 => Function.Injective x) = F at hF
  have e : ∑ q ∈ F ×ˢ univ, (v q.2 : ℝ) * P q.1 (fun _ => q.2) =
      ∑ q ∈ W, (v q.2 : ℝ) * P q.1 fun _ => q.2 := by
    symm
    refine sum_subset (fun q hq => ?_) fun q hq hq' => ?_
    · exact mem_product.2 ⟨(hF _).2 (hw hq), mem_univ _⟩
    · have hinj := (hF _).1 (mem_product.1 hq).1
      rw [hP]
      by_cases h2 : q.2 ∈ M7.N (q.1 2)
      · by_cases h0 : q.2 ∈ M7.N (q.1 0)
        · by_cases h1 : q.2 ∈ M7.N (q.1 1)
          · exact absurd (hs q.1 hinj q.2 h0 h1 h2) hq'
          · rw [hp _ _ _ _ (.inr h1)]; simp
        · rw [hp _ _ _ _ (.inl h0)]; simp
      · rw [hm _ _ h2]; simp
  rw [e, h', Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, hP, hP]
  simp only [wins, term, both]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  change _ * (_ * m z _) + _ * (_ * m z _) = _
  ring

theorem dest_mem : ∀ z k, dest z k ∈ M7.N z := by decide

theorem sum_dest {m : Fin 7 → ℝ} (z : Fin 7) (hm : ∀ c, c ∉ M7.N z → m c = 0) :
    ∑ k, m (dest z k) = ∑ c, m c := by
  rw [← sum_image (f := m) (s := univ) (g := dest z) fun a _ b _ h => dest_injective z h]
  refine sum_subset (subset_univ _) fun c _ hc => hm c fun h => hc ?_
  obtain ⟨k, hk⟩ := (mem_N z c).1 h
  exact mem_image.2 ⟨k, mem_univ _, hk⟩

/-- It is enough to consider deterministic moves of agent 3. -/
theorem le_of_deterministic {v : Fin 7 → ℕ} {B : ℝ}
    (hB : ∀ p : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ, Correlation p → ∀ g : Fin 7 → Fin 3,
      ∑ z, term v p z (g z) ≤ B)
    {P : Behaviour 3 (Fin 7) (Fin 7)} (hP : IsOneClassical M7.N .distinct P) :
    weightedScore v P ≤ B := by
  refine weightedScore_le_of_third (fun Q hQ => ?_) hP
  obtain ⟨p, m, hc, h0, h1, h2, h3, h4⟩ := exists_correlation Q hQ
  rw [weightedScore_eq h2 h3 h4]
  choose g hg using fun z => exists_max_image (univ : Finset (Fin 3)) (term v p z) univ_nonempty
  refine le_trans (sum_le_sum fun z _ => ?_) (hB p hc g)
  calc ∑ k, term v p z k * m z (dest z k)
      ≤ ∑ k, term v p z (g z) * m z (dest z k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ((hg z).2 k (mem_univ k)) (h0 _ _)
    _ = term v p z (g z) := by rw [← mul_sum, sum_dest z (h2 z), h1, mul_one]

/-- The score for uniformly random starts when some agent is classical. -/
theorem score_le_of_oneClassical {P : Behaviour 3 (Fin 7) (Fin 7)}
    (hP : IsOneClassical M7.N .distinct P) : score .distinct P ≤ (38 + 8 * √2) / 7 := by
  rw [← weightedScore_one]
  exact le_of_deterministic (fun _ hc g => uniform_le hc g) hP

/-- The score for the biased starts when some agent is classical. -/
theorem biasedScore_le_of_oneClassical {P : Behaviour 3 (Fin 7) (Fin 7)}
    (hP : IsOneClassical M7.N .distinct P) : weightedScore bias P ≤ 88 / 7 :=
  le_of_deterministic (fun _ hc g => biased_le hc g) hP

end Rendezvous.Fano
