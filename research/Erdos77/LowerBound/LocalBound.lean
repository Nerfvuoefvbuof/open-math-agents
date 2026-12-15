import Lower
import Hypergraph
import Spencer

/-!
# The Spencer leading constant for diagonal Ramsey numbers

Apply the counting criterion to the hypergraph on the edges of the complete
graph. Its hyperedges are all sets of edges spanned by k vertices.
-/

open SimpleGraph Finset Filter Real
namespace Erdos77Bounds

/-- Each graph edge lies in exactly (n-2 choose k-2) of the k-cliques. -/
theorem pair_degree {n k : ℕ} (hk : 2 ≤ k) (x : Pair n) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun s => x ∈ pairsIn s)).card = (n-2).choose (k-2) := by
  let A : Finset (Fin n) := {x.1.1, x.1.2}
  have ha : A.card = 2 := card_pair (ne_of_lt x.2)
  have h : (fun s => x ∈ pairsIn s) = (fun s => A ⊆ s) := by
    funext s
    simp [pairsIn, A, insert_subset_iff]
  simp only [h]
  rw [card_filter_powersetCard_subset A univ k (subset_univ A) (ha ▸ hk : A.card ≤ k),
    ha, card_univ, Fintype.card_fin]

theorem clique_criterion : spencerCriterion := by
  intro n k β hk hb hb' hD
  have hm : 2 ≤ k.choose 2 :=
    (by decide : 2 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hk)
  obtain ⟨c, hc⟩ := hypergraph_two_color
    ((univ : Finset (Fin n)).powersetCard k) pairsIn hm
    (fun s hs => by rw [pairsIn_card, (mem_powersetCard.mp hs).2, Nat.choose_two_right])
    (fun x => (pair_degree (by omega : 2 ≤ k) x).le) hb hb' hD
  obtain ⟨C, hC, hCc⟩ := exists_graph_of_good c hc
  exact diagonalRamsey_gt_of_counterexample C hC hCc

/-- An explicit lower bound for every k ≥ 3. -/
theorem factorial_lower {k : ℕ} (hk : 3 ≤ k) :
    (spencerScale k) ^ (1 / ((k-2 : ℕ) : ℝ)) + 2 < (diagonalRamsey k : ℝ) :=
  spencer_finite clique_criterion hk

/-- The asymptotic lower bound with Spencer's leading constant. -/
theorem linear_lower {c : ℝ} (hc : c < √2 / exp 1) :
    ∀ᶠ k : ℕ in atTop, c * k * (√2)^k < (diagonalRamsey k : ℝ) :=
  spencer_asymptotic clique_criterion hc

end Erdos77Bounds

#print axioms Erdos77Bounds.factorial_lower
#print axioms Erdos77Bounds.linear_lower
