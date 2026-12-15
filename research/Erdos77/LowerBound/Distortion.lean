import PlantAverage
import GridAverage
import RiskSum

/-!
# Combining charges on two different probability spaces

A multiple-coordinate or competing-test hazard is charged on the old
configuration. A single-coordinate failure is charged on the transition.
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {Ω ι : Type*} [Fintype Ω]

theorem distortion_split (μ : Ω → ℝ) (bg : Ω → Prop) (test : ι → Ω → Prop)
    (K : ι → Ω → Ω → ℝ) (i : ι) (A B : Ω → Prop)
    (hμ : ∀ w, 0 ≤ μ w) (hs : ∀ w, 0 < μ w → bg w)
    (hn : ∀ w v, 0 ≤ K i w v) (hr : ∀ w, ∑ v, K i w v = 1)
    (hc : ∀ w v, bg w → 0 < K i w v → ¬plantGood bg test i w v → A v ∨ B w) :
    testDistortion bg test K μ i ≤
      (∑ w, μ w * ∑ v, if A v then K i w v else 0) + riskMass μ B := by
  unfold testDistortion riskMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  by_cases hb : B w
  · rw [if_pos hb]
    have h0 : 0 ≤ ∑ v, if A v then K i w v else 0 := by
      apply sum_nonneg
      intro v _
      split
      · exact hn w v
      · exact le_rfl
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (hμ w) h0))
    apply mul_le_of_le_one_right (hμ w)
    rw [← hr w]
    apply sum_le_sum
    intro v _
    split
    · exact hn w v
    · exact le_rfl
  rw [if_neg hb, add_zero]
  rcases (hμ w).eq_or_lt with hw|hw
  · rw [← hw,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (hμ w)
  apply sum_le_sum
  intro v _
  split
  · split
    · exact hn w v
    · exact le_rfl
  · rename_i hbad
    rcases (hn w v).eq_or_lt with hv|hv
    · rw [← hv]
      simp
    rw [if_pos ((hc w v (hs w hw) hv hbad).resolve_right hb)]

theorem distortion_average {J : Finset ι} (g : ↥J → ℝ) (f : ι → ℝ)
    {m : ℝ} (hj : J.Nonempty)
    (hg : ∀ i : ↥J, g i ≤ f i + 5/m)
    (hf : (∑ i ∈ J, f i) / J.card ≤ 15/m) :
    (∑ i : ↥J, g i) / J.card ≤ 20/m := by
  have hc : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hj
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hg i)) hc.le)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have he : (∑ i : ↥J, f i) = ∑ i ∈ J.attach, f i := by simp
  rw [he]
  rw [add_div,mul_div_cancel_left₀ _ hc.ne']
  rw [← sum_attach J f] at hf
  exact (add_le_add hf (le_refl (5/m))).trans_eq (by ring)

end
end Erdos77Bounds
#print axioms Erdos77Bounds.distortion_split
