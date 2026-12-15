import HazardCost
import CostCutoffs

/-!
# Uniform estimates for the clique family

The same overlap margin controls each fixed clique, the relative
codegree of two variables, and the cumulative loss from planting.
-/

namespace Erdos77Bounds

open Finset Filter Real

private lemma pairsIn_injOn {n k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn pairsIn (↑((univ : Finset (Fin n)).powersetCard k) : Set (Finset (Fin n))) := by
  intro A hA B hB he
  have ha : A.card = k := (mem_powersetCard.mp hA).2
  have hb : B.card = k := (mem_powersetCard.mp hB).2
  apply eq_of_subset_of_card_le _ (hb.trans ha.symm).le
  intro x hx
  obtain ⟨y, hy⟩ : (A.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx, ha]
    omega
  obtain ⟨hne, hym⟩ := mem_erase.mp hy
  rcases lt_or_gt_of_ne hne with h | h
  · let e : Pair n := ⟨(y,x), h⟩
    have hem : e ∈ pairsIn A := mem_filter.mpr ⟨mem_univ _, hym, hx⟩
    rw [he] at hem
    exact (mem_filter.mp hem).2.2
  · let e : Pair n := ⟨(x,y), h⟩
    have hem : e ∈ pairsIn A := mem_filter.mpr ⟨mem_univ _, hx, hym⟩
    rw [he] at hem
    exact (mem_filter.mp hem).2.1

private lemma family_codegree {m H d c : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hd : (d:ℝ) ≤ 2^(m-1)) (hc : (c:ℝ) ≤ d*δ)
    (hδ : 0 ≤ δ) (hbudget : (m:ℝ)^30 * ((m:ℝ)^13)^H * δ ≤ 1) :
    (c:ℝ) * (m:ℝ)^16 ≤ (2:ℝ)^(m-1) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : (m:ℝ)^16 * δ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ) hbudget
    exact (pow_le_pow_right₀ hm1 (by decide : 16 ≤ 30)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hm1)))
  calc
    _ ≤ ((d:ℝ) * δ) * (m:ℝ)^16 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (d:ℝ) * ((m:ℝ)^16 * δ) := by ring
    _ ≤ _ := (mul_le_of_le_one_right (by positivity) hx).trans hd

/-- All hypotheses for the suppression estimate hold on a common tail. -/
theorem family_cutoffs {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ k : ℕ in atTop,
      let n := ⌊ramseyTarget k⌋₊
      let m := k.choose 2
      let I := (univ : Finset (Fin n)).powersetCard k
      let p := 10 * log (m : ℝ) / m
      let D := ⌈300 * log (m : ℝ)⌉₊
      let h := ⌈5 * log (m : ℝ) / (-log r)⌉₊
      let H := 1 + D*h
      let d := (n-2).choose (k-2)
      let c := (n-3).choose (k-3)
      let δ := 1 / (2:ℝ)^((k:ℝ)/8)
      24 ≤ m ∧ 2 ≤ H ∧ H ≤ m ∧ 0 < p ∧ p ≤ 1/3 ∧
      FamilyBound I pairsIn m d c δ ∧ Set.InjOn pairsIn (↑I : Set (Finset (Fin n))) ∧
      (d:ℝ) ≤ 2^(m-1) ∧ (c:ℝ)*(m:ℝ)^16 ≤ 2^(m-1) ∧
      (m:ℝ)^30 * ((m:ℝ)^13)^H * δ ≤ 1 := by
  have he : Real.exp (-0.967) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  filter_upwards [eventually_ge_atTop 24, degree_eventually he, budget_margin hr hr',
    cost_cutoffs hr hr', pairCount_tendsto.eventually (tree_cutoffs hr hr'),
    eventually_target_overlap] with k hk hd hbudget hc ht hov
  let n := ⌊ramseyTarget k⌋₊
  let m := k.choose 2
  let d := (n-2).choose (k-2)
  have hm : 24 ≤ m := (by decide : 24 ≤ Nat.choose 24 2).trans (Nat.choose_le_choose 2 hk)
  have hm1 : 1 ≤ m := (by decide : 1 ≤ 24).trans hm
  obtain ⟨hk2, _, _, hH, hHm, _⟩ := hc
  obtain ⟨hkn, hn, _⟩ := ramseyTarget_window hk
  have hcode := cycle_codegree hk hkn hn
  change (d:ℝ)*2 / 2^m < 1 at hd
  rw [div_lt_iff₀ (by positivity), one_mul] at hd
  have hd' : (d:ℝ) ≤ 2^(m-1) := by
    have heq : (2:ℝ)^m = 2^(m-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    linarith
  refine ⟨hm, hH, hHm, ht.2.2.1, ht.2.2.2.le.trans (by norm_num), ?_,
    pairsIn_injOn hk2, hd', family_codegree hm1 hd' hcode (by positivity) hbudget, hbudget⟩
  refine ⟨?_, fun x => (pair_degree hk2 x).le, fun _ _ h => pair_codegree_nat (by omega) h,
    ?_, ?_, hcode, by positivity⟩
  · intro i hi
    rw [pairsIn_card, (mem_powersetCard.mp hi).2, ← Nat.choose_two_right]
  · intro i hi
    exact (weighted_fixed_overlap (mem_powersetCard.mp hi).2).trans hov
  · change (d:ℝ) / 2^m ≤ 1
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]

end Erdos77Bounds

#print axioms Erdos77Bounds.family_cutoffs
