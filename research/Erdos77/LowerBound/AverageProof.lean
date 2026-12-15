import TransitionCover
import CandidatePrice

/-!
# Verifying the averaged planting estimate

Fix an arbitrary dominated distribution and a label with enough
candidates. Charge the hazards for each fixed candidate at cost 5/m,
then use uniform sampling of that candidate for the remaining 15/m.
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {V ι α : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {I : Finset ι} {E : ι → Finset V} {S P : Finset V} {h D H m M d c : ℕ}
    {p δ : ℝ} {L : Finset α} {u : α → V}

set_option maxHeartbeats 140000 in
theorem FamilyBound.average (F : FamilyBound I E m d c δ)
    (hm : 24 ≤ m) (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H) (hHm : H ≤ m)
    (hp : 0 < p) (hp' : p ≤ 1/3) (heq : p = 10 * log m / m)
    (hinj : Set.InjOn E (↑I : Set ι))
    (hc16 : (c:ℝ)*(m:ℝ)^16 ≤ 2^(m-1))
    (hbudget : (m:ℝ)^30 * ((m:ℝ)^13)^H * δ ≤ 1)
    (hP : P.card ≤ H*m) (hu : Set.InjOn u (↑L : Set α)) (huP : ∀ x ∈ L, u x ∈ P)
    (hM : 0 < M)
    (hs : ∀ T ⊆ S \ P, stableOn (exp (2 / (m : ℝ)^2)) (gridGuardedMass I E p h D H M) T)
    (y : Grid V M) : averageEstimate I E p h D H m S P y L u (20/m) := by
  unfold averageEstimate
  dsimp only
  intro μ hμ htotal hchange i hj
  let A := allowedCliques I E S
  let U := S \ P
  let bg := gridSurvives (M := M) I E h D H U
  let test := leafTestPass A E P L u y
  let K := leafTestKernel A E P L u p y
  have hp1 : p < 1 := by linarith
  have hz : 1 ≤ exp (2/(m:ℝ)^2) := one_le_exp (by positivity)
  have hb (w) : μ w ≤ exp (H:ℝ) / gridGuardedMass I E p h D H M U *
      (if gridSurvives I E h D H U w then gridMass p w else 0) := hchange w
  have hsurv (w) (hw : 0 < μ w) : bg w := by
    by_contra hn
    have ht := hb w
    change ¬ gridSurvives I E h D H U w at hn
    rw [if_neg hn,mul_zero] at ht
    exact (not_le.mpr hw) ht
  have B : HazardBound E U μ H m p := by
    refine ⟨by omega,heq,hp.le,hμ,?_⟩
    intro J R hW
    exact grid_danger_bound I E h D H U hp hp1 hM hz hs μ H hb hμ J R hW
  refine candidate_mass_bound I E h D H m c S P (u i) (gridColor y (u i)) (gridScore y (u i))
    hp hp' h₂ hH F.size hs μ hμ htotal hb F.codeg (by omega) hHm hc16 hj (fun j => testDistortion bg test K μ ⟨i,j⟩) ?_
  intro j
  let t : LeafTest A E P L u := ⟨i,j⟩
  let R := leafTestBlock A E P L u t
  let single := fun v : Grid V M =>
    ∃ T ⊆ U, ¬gridSurvives I E h D H T v ∧ (T ∩ R).card = 1
  have hi : j.val ∈ I := (mem_filter.mp (mem_filter.mp j.property).1).1
  have hr : R ⊆ E j.val := erase_subset _ _
  have hbound := F.risk B hi hr hP hHm hm hbudget
  have hn (w v) : 0 ≤ K t w v := plantKernel_nonneg hp hp1 _ _ _ w v
  have hrow (w) : ∑ v, K t w v = 1 := plantKernel_row hp hp1 _ _ _ w
  have ht := distortion_split μ bg test K t single (hazard I E S P R j.val m H)
    hμ hsurv hn hrow (bad_transition h₂ hH F.size hinj hu huP y t)
  refine ht.trans (add_le_add ?_ hbound)
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (hμ w)
  unfold gridSingleMass
  apply sum_le_sum
  intro v _
  unfold single R t U K A leafTestKernel leafTestBlock
  split_ifs <;> rfl

end
end Erdos77Bounds
#print axioms Erdos77Bounds.FamilyBound.average
