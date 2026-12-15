import Obligations
import Cutoff
import OverlapTarget

/-!
# Two explicit hypotheses for the proposed improvement

The pair of estimates in 'massInputs' remains to be proved. All parameters,
sample spaces, event families, and costs are fixed. In particular the
hypotheses assert inequalities for restricted sets of graph variables.
-/

namespace Erdos77Bounds
open SimpleGraph Real Finset Filter

theorem pairCount_tendsto : Tendsto (fun k : ℕ => k.choose 2) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m+3)] with k hk
  apply (show m ≤ (m+3).choose 2 from ?_).trans (Nat.choose_le_choose 2 hk)
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have : m+3-1 = m+2 := by omega
  rw [this]
  nlinarith

/-- The rate, clique overlap bound, degree and cutoff conditions may all
be used as hypotheses when proving the two local estimates. -/
def massInputs : Prop :=
  ∀ b : ℝ, 0 < b → b < 0.4 → mapRate b (g b) < 1 →
    ∀ᶠ k : ℕ in atTop,
      let n := ⌊ramseyTarget k⌋₊
      let m := k.choose 2
      let I := (univ : Finset (Fin n)).powersetCard k
      let p := 10 * log (m : ℝ) / m
      let D := ⌈300 * log (m : ℝ)⌉₊
      let r := mapRate b (g b)
      let h := ⌈5 * log (m : ℝ) / (-log r)⌉₊
      let H := 1 + D*h
      (((n-2).choose (k-2) : ℕ) : ℝ) * 2 / 2^m < b →
      (∑ j ∈ Ico 3 k, overlapTerm n k j) ≤ 1 / (2 : ℝ) ^ ((k : ℝ)/8) →
      0 < p → p < 1 → 0 < D → 0 < h → H ≤ m →
      (∀ s : ℕ, rootFactor m r s = if s < h then (1 : ℝ) / (m : ℝ)^5 else 1) →
      rareEstimate I pairsIn p h D H m ∧ pointedEstimate I pairsIn p h D H m b

theorem local_of_massInputs (hin : massInputs) : localCliqueEstimate := by
  intro b hb hb' hr
  have hpos : 0 < mapRate b (g b) := by
    have ht : 0 < exp 0.967 - 1 + g b := by
      linarith [add_one_le_exp 0.967, g_nonneg b]
    exact mul_pos hb (div_pos ht (by norm_num))
  filter_upwards [hin b hb hb' hr, eventually_target_overlap,
    pairCount_tendsto.eventually (cutoffs hpos hr)] with k hin' hov hc
  intro hd
  obtain ⟨hp,hp',hD,hh,hH,hf⟩ := hc
  obtain ⟨he,ht⟩ := hin' hd hov hp hp' hD hh hH hf
  have hk : 2 ≤ k := by
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at hH
    omega
  apply cliqueStep_of_pair hk hp hp' hh _ _ hH he ht
  · exact le_trans (Nat.le_mul_of_pos_left _ hD) (Nat.le_add_left _ _)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _

/-- Conditional lower bound. Both probability estimates are still required. -/
theorem proposed_lower (h : massInputs) :
    ∀ᶠ k : ℕ in atTop, √2 / exp 1 * (√2)^k *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2.967) < (diagonalRamsey k : ℝ) :=
  improvement_of_local_estimate (local_of_massInputs h)

end Erdos77Bounds

#print Erdos77Bounds.massInputs
#print axioms Erdos77Bounds.proposed_lower
