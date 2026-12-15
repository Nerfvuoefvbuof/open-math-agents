import LocalBound
import Overlap

/-!
# Counting intersecting cliques

An edge variable is an ordered pair of graph vertices with smaller
endpoint first. A clique is indexed by its set of vertices. We bound the
codegree of two variables and sum the overlap weights of all ordered
pairs of distinct cliques rooted at a fixed variable.
-/

namespace Erdos77Bounds

open Finset

variable {n k j : ℕ} {A B : Finset (Fin n)}

/-- Shared edge variables are exactly the pairs on shared vertices. -/
theorem pairsIn_inter (A B : Finset (Fin n)) :
    pairsIn A ∩ pairsIn B = pairsIn (A ∩ B) := by
  ext x
  simp [pairsIn, and_assoc, and_left_comm]

theorem pairsIn_inter_card (A B : Finset (Fin n)) :
    (pairsIn A ∩ pairsIn B).card = (A ∩ B).card.choose 2 := by
  rw [pairsIn_inter, pairsIn_card, Nat.choose_two_right]

/-- Record the shared vertices and the new vertices separately. These two
sets determine the second clique. -/
theorem clique_inter_count (hA : A.card = k) (j : ℕ) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun B => (A ∩ B).card = j)).card ≤ k.choose j * (n-k).choose (k-j) := by
  let T := A.powersetCard j ×ˢ (univ \ A).powersetCard (k-j)
  have hT : T.card = k.choose j * (n-k).choose (k-j) := by
    unfold T
    rw [card_product, card_powersetCard, card_powersetCard,
      card_sdiff_of_subset (subset_univ A), hA, card_univ, Fintype.card_fin]
  rw [← hT]
  apply card_le_card_of_injOn (fun B => (A ∩ B, B \ A))
  · intro B hB
    obtain ⟨hB, hAB⟩ := mem_filter.mp hB
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, hAB⟩,
      mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · rw [card_sdiff, (mem_powersetCard.mp hB).2, hAB]
  · intro B _ C _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h' := congrArg₂ (fun P Q : Finset (Fin n) => Q ∪ P) h₁ h₂
    simpa only [inter_comm A, sdiff_union_inter] using h'

private theorem three_vertices_of_two_pairs (h : 2 ≤ (pairsIn A).card) :
    3 ≤ A.card := by
  rw [pairsIn_card, ← Nat.choose_two_right] at h
  by_contra! h'
  exact (by decide : ¬ 2 ≤ Nat.choose 2 2)
    (h.trans (Nat.choose_le_choose 2 (by omega)))

/-- Two distinct edges have at least three endpoints between them. Fixing
three of those endpoints leaves at most C(n-3,k-3) choices. -/
theorem pair_codegree_nat (hk : 3 ≤ k) {x y : Pair n} (hxy : x ≠ y) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun A => x ∈ pairsIn A ∧ y ∈ pairsIn A)).card ≤
        (n-3).choose (k-3) := by
  let U : Finset (Fin n) := {x.1.1, x.1.2, y.1.1, y.1.2}
  have hU : 3 ≤ U.card := by
    apply three_vertices_of_two_pairs
    rw [← card_pair hxy]
    apply card_le_card
    simp [insert_subset_iff, pairsIn, U]
  obtain ⟨W, hWU, hW⟩ := exists_subset_card_eq hU
  let T := ((univ : Finset (Fin n)).powersetCard k).filter (fun A => W ⊆ A)
  have hT : T.card = (n-3).choose (k-3) := by
    unfold T
    rw [card_filter_powersetCard_subset W univ k (subset_univ W) (by omega),
      hW, card_univ, Fintype.card_fin]
  rw [← hT]
  apply card_le_card
  intro A hA
  obtain ⟨ha, hx, hy⟩ := mem_filter.mp hA
  refine mem_filter.mpr ⟨ha, hWU.trans ?_⟩
  simp only [pairsIn, mem_filter, mem_univ, true_and] at hx hy
  simp [U, insert_subset_iff, hx, hy]

/-- Express the degree through three fixed vertices via the degree
through two fixed vertices. -/
theorem pair_codegree_eq (hk : 3 ≤ k) (hkn : k ≤ n) :
    ((n-3).choose (k-3) : ℝ) =
      ((n-2).choose (k-2) : ℝ) * (k-2 : ℕ) / (n-2 : ℕ) := by
  have he := Nat.choose_mul (n := n-2) (k := k-2) (s := 1) (by omega)
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.sub_sub, Nat.sub_sub] at he
  rw [eq_div_iff (by exact_mod_cast (show n-2 ≠ 0 by omega) :
    ((n-2 : ℕ) : ℝ) ≠ 0), mul_comm]
  exact_mod_cast he.symm

/-- Real-valued codegree bound in terms of the degree through one edge. -/
theorem pair_codegree (hk : 3 ≤ k) (hkn : k ≤ n) {x y : Pair n} (hxy : x ≠ y) :
    ((((univ : Finset (Fin n)).powersetCard k).filter
      (fun A => x ∈ pairsIn A ∧ y ∈ pairsIn A)).card : ℝ) ≤
      ((n-2).choose (k-2) : ℝ) * (k-2 : ℕ) / (n-2 : ℕ) := by
  rw [← pair_codegree_eq hk hkn]
  exact_mod_cast pair_codegree_nat hk hxy

private theorem overlap_index (hA : A.card = k) (hB : B.card = k)
    (hne : B ≠ A) (hcommon : 2 ≤ (pairsIn A ∩ pairsIn B).card) :
    (A ∩ B).card ∈ Ico 3 k := by
  rw [pairsIn_inter] at hcommon
  refine mem_Ico.mpr ⟨three_vertices_of_two_pairs hcommon, ?_⟩
  by_contra! h
  have h₁ : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (hA.trans_le h)
  have h₂ : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (hB.trans_le h)
  exact hne (h₂.symm.trans h₁)

/-- For a fixed first clique, sum over second cliques sharing at least
two edge variables. The denominator charges the edges of the second
clique only. -/
theorem weighted_fixed_overlap (hA : A.card = k) :
    (∑ B ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (fun B => B ≠ A ∧ 2 ≤ (pairsIn A ∩ pairsIn B).card),
        (2 : ℝ) ^ (pairsIn A ∩ pairsIn B).card / 2 ^ (k.choose 2)) ≤
      ∑ j ∈ Ico 3 k, overlapTerm n k j := by
  let I := (univ : Finset (Fin n)).powersetCard k
  let J := I.filter (fun B => B ≠ A ∧ 2 ≤ (pairsIn A ∩ pairsIn B).card)
  have hm : ∀ B ∈ J, (A ∩ B).card ∈ Ico 3 k := by
    intro B hB
    obtain ⟨hb, hne, hc⟩ := mem_filter.mp hB
    exact overlap_index hA (mem_powersetCard.mp hb).2 hne hc
  rw [← sum_fiberwise_of_maps_to (g := fun B => (A ∩ B).card) hm]
  apply sum_le_sum
  intro j _
  let T := J.filter (fun B => (A ∩ B).card = j)
  have hc : T.card ≤ k.choose j * (n-k).choose (k-j) := by
    apply le_trans _ (clique_inter_count hA j)
    apply card_le_card
    intro B hB
    obtain ⟨hb, he⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1, he⟩
  calc
    _ = ∑ _ ∈ T, (2 : ℝ) ^ (j.choose 2) / 2 ^ (k.choose 2) := by
      apply sum_congr rfl
      intro B hB
      rw [pairsIn_inter_card, (mem_filter.mp hB).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, overlapTerm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hc

/-- Charge both cliques and sum over all ordered pairs whose first
clique contains the specified edge. -/
theorem weighted_pair_overlap (hk : 2 ≤ k) (v : Pair n) :
    (∑ A ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun A => v ∈ pairsIn A),
      ∑ B ∈ ((univ : Finset (Fin n)).powersetCard k).filter
        (fun B => B ≠ A ∧ 2 ≤ (pairsIn A ∩ pairsIn B).card),
          (2 : ℝ) ^ (pairsIn A ∩ pairsIn B).card / 2 ^ (2 * k.choose 2)) ≤
      ((n-2).choose (k-2) : ℝ) / 2 ^ (k.choose 2) *
        ∑ j ∈ Ico 3 k, overlapTerm n k j := by
  let U := ((univ : Finset (Fin n)).powersetCard k).filter (fun A => v ∈ pairsIn A)
  calc
    _ ≤ ∑ _ ∈ U, (∑ j ∈ Ico 3 k, overlapTerm n k j) / 2 ^ (k.choose 2) := by
      apply sum_le_sum
      intro A hA
      have ha : A.card = k := (mem_powersetCard.mp (mem_filter.mp hA).1).2
      simp only [two_mul, pow_add, div_mul_eq_div_div, ← sum_div]
      have h := weighted_fixed_overlap ha
      rw [← sum_div] at h
      exact div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, show U.card = _ from pair_degree hk v,
        ← mul_div_assoc, div_mul_eq_mul_div]

end Erdos77Bounds
