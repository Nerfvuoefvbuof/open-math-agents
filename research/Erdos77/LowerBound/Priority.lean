import Canonical

/-!
# Joint law of winning leaf priorities

Swap two label-index pairs sharing a label. This exchanges their
probabilities of winning at that label without changing the outcomes
at any of the other labels. Thus a single uniform permutation suffices
to realize the product law.
-/

namespace Erdos77Bounds
open Finset Equiv Classical
noncomputable section

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
  (X : Finset V) (A : V → Finset ι) (r : V → ι)

/-- Each designated leaf r x wins among the candidates A x. -/
def priorityWins : Finset (Perm (V × ι)) :=
  univ.filter fun π => ∀ x ∈ X, ∀ j ∈ A x, leafRank π x (r x) ≤ leafRank π x j

private def winSlot (x : V) (i : ι) : Finset (Perm (V × ι)) :=
  (priorityWins X A r).filter fun π => ∀ j ∈ A x, leafRank π x i ≤ leafRank π x j

private theorem winSlot_le {x : V} (hx : x ∉ X) {i j : ι} (hj : j ∈ A x) :
    (winSlot X A r x i).card ≤ (winSlot X A r x j).card := by
  let σ := swap (x,i) (x,j)
  apply card_le_card_of_injOn (fun π => σ.trans π)
  · intro π hπ
    obtain ⟨hX, hi⟩ := mem_filter.mp hπ
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro y hy k hk
      have hne : y ≠ x := fun e => hx (e ▸ hy)
      have hfix (a : ι) : σ (y,a) = (y,a) :=
        swap_apply_of_ne_of_ne (fun e => hne (congrArg Prod.fst e))
          (fun e => hne (congrArg Prod.fst e))
      simpa only [leafRank, trans_apply, hfix] using (mem_filter.mp hX).2 y hy k hk
    · intro k hk
      have hji : σ (x,j) = (x,i) := swap_apply_right _ _
      by_cases hki : k = i
      · subst k
        have hij : σ (x,i) = (x,j) := swap_apply_left _ _
        simpa only [leafRank, trans_apply, hij, hji] using hi j hj
      by_cases hkj : k = j
      · subst k
        exact le_rfl
      have hfix : σ (x,k) = (x,k) :=
        swap_apply_of_ne_of_ne (fun e => hki (congrArg Prod.snd e))
          (fun e => hkj (congrArg Prod.snd e))
      simpa only [leafRank, trans_apply, hji, hfix] using hi k hk
  · intro π _ τ _ he
    apply Equiv.ext
    intro a
    obtain ⟨b, rfl⟩ := σ.surjective a
    exact congrArg (fun e : Perm (V × ι) => e b) he

private theorem win_insert {x : V} (hx : x ∉ X) (hr : r x ∈ A x) :
    (priorityWins (insert x X) A r).card * (A x).card = (priorityWins X A r).card := by
  have hu : priorityWins X A r = (A x).biUnion (winSlot X A r x) := by
    ext π
    constructor
    · intro hπ
      obtain ⟨i, hi, hmin⟩ := exists_min_image (A x) (leafRank π x) ⟨_,hr⟩
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hπ, hmin⟩⟩
    · intro hπ
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hπ
      exact (mem_filter.mp hi).1
  have hd : (↑(A x) : Set ι).PairwiseDisjoint (winSlot X A r x) := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro π hπi hπj
    exact hne (leafRank_injective π x
      (le_antisymm ((mem_filter.mp hπi).2 j hj) ((mem_filter.mp hπj).2 i hi)))
  have he : priorityWins (insert x X) A r = winSlot X A r x (r x) := by
    ext π
    simp [priorityWins, winSlot, and_comm]
  rw [he, hu, card_biUnion hd, mul_comm]
  calc
    _ = ∑ _i ∈ A x, (winSlot X A r x (r x)).card := by rw [sum_const, smul_eq_mul]
    _ = _ := sum_congr rfl fun i hi =>
      le_antisymm (winSlot_le X A r hx hi) (winSlot_le X A r hx hr)

theorem priorityWins_count (hr : ∀ x ∈ X, r x ∈ A x) :
    (priorityWins X A r).card * ∏ x ∈ X, (A x).card = Fintype.card (Perm (V × ι)) := by
  induction X using Finset.induction_on with
  | empty => simp [priorityWins]
  | @insert x X hx ih =>
    rw [prod_insert hx, ← mul_assoc, win_insert X A r hx (hr x (mem_insert_self _ _))]
    exact ih fun y hy => hr y (mem_insert_of_mem hy)

/-- The exact joint winning probability under the uniform permutation. -/
theorem priorityWins_probability (hr : ∀ x ∈ X, r x ∈ A x) :
    ((priorityWins X A r).card : ℝ) / Fintype.card (Perm (V × ι)) =
      ∏ x ∈ X, (1 : ℝ) / (A x).card := by
  have hp : (0 : ℝ) < Fintype.card (Perm (V × ι)) := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < ∏ x ∈ X, ((A x).card : ℝ) := by
    apply prod_pos
    intro x hx
    exact_mod_cast card_pos.mpr ⟨r x, hr x hx⟩
  rw [prod_div_distrib, prod_const_one, div_eq_div_iff hp.ne' hq.ne', one_mul]
  exact_mod_cast priorityWins_count X A r hr

end
end Erdos77Bounds

#print axioms Erdos77Bounds.priorityWins_probability
