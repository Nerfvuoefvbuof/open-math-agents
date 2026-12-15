import AverageProof
import FamilyCutoffs
import MainBound

/-!
# The constant-term improvement for diagonal Ramsey numbers

First prove the suppression inequality by uniform planting in a finite
product space. Transport back to the order experiment, sum the costs of
all labelled traces and use positive survival to extract the colouring.
The argument gives an eventual inequality with no free parameters.
-/

namespace Erdos77Bounds
open SimpleGraph Finset Classical Real Filter

theorem suppression_verified : suppressionInputs := by
  intro r hr hr'
  filter_upwards [family_cutoffs hr hr'] with k hk
  obtain ⟨hm,h₂,hHm,hp,hp',F,hinj,hd,hc,hbudget⟩ := hk
  let n := ⌊ramseyTarget k⌋₊
  let m := k.choose 2
  let I := (univ : Finset (Fin n)).powersetCard k
  let p := 10 * log (m:ℝ) / m
  let D := ⌈300 * log (m:ℝ)⌉₊
  let h := ⌈5 * log (m:ℝ) / (-log r)⌉₊
  let H := 1+D*h
  have hp1 : p < 1 := lt_of_le_of_lt hp' (by norm_num)
  have hH : 1+D*(h-1) ≤ H := Nat.add_le_add_left (Nat.mul_le_mul_left D (Nat.sub_le _ _)) _
  have hdeg (x) : ((I.filter fun i => x ∈ pairsIn i).card : ℝ) ≤ (2:ℝ)^(m-1) :=
    le_trans (Nat.cast_le.mpr (F.deg x)) hd
  change suppressionEstimate I pairsIn p h D H m
  intro S P _ _ hP s hs L u hu huP
  have hL : L.card ≤ H := (card_le_univ _).trans (by simpa using hs)
  filter_upwards [eventually_gt_atTop 0] with M hM
  intro hstable y
  have hQ := (hstable _ Subset.rfl).1
  apply suppressed_of_loss F.size hp hp1
  apply lossEstimate_of_average hp hp1 (by positivity) hdeg hL hQ
  exact F.average hm h₂ hH hHm hp hp' rfl hinj hc hbudget hP hu huP hM hstable y

/-- A lower bound for R(k,k), with constant term −2.967 inside the
factor multiplying (√2/e) (√2)^k. The logarithms are natural. -/
theorem verified_lower :
    ∀ᶠ k : ℕ in atTop, √2 / exp 1 * (√2)^k *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2.967) < (diagonalRamsey k : ℝ) :=
  improvement_of_suppression suppression_verified

end Erdos77Bounds

#check Erdos77Bounds.verified_lower
#print axioms Erdos77Bounds.suppression_verified
#print axioms Erdos77Bounds.verified_lower
