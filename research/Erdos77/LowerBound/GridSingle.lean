import GridPlant
import GridRisk

/-!
# Single intersections with a planted block

If a failing set meets the block in exactly one coordinate, updating
that coordinate alone already forces a failure. A union bound then uses
the density bound for a single planted coordinate.
-/

namespace Erdos77Bounds
open Finset Classical Function
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] {M : ℕ} {p : ℝ}

theorem plant_single_failure (I : Finset ι) (E : ι → Finset V) (h D H : ℕ)
    (U : Finset V) (hp : 0 < p) (hp' : p ≤ 1/3) (R : Finset V)
    (b : Bool) (r : Fin M) (w : Grid V M) :
    (∑ v, if ∃ T ⊆ U, ¬gridSurvives I E h D H T v ∧ (T ∩ R).card = 1 then
      plantKernel p R b r w v else 0) ≤
    3 * ∑ x ∈ R, gridRisk I E p h D H U w x := by
  let g := fun (x : V) (d : GridCoord M) =>
    if ¬gridSurvives I E h D H U (Function.update w x d) then (1 : ℝ) else 0
  have hg (x : V) (d : GridCoord M) : 0 ≤ g x d := by unfold g; split <;> norm_num
  have hpos := plantKernel_nonneg hp (show p < 1 by linarith) R b r w
  calc
    _ ≤ ∑ v, ∑ x ∈ R, plantKernel p R b r w v * g x (v x) := by
      apply sum_le_sum
      intro v _
      have hn (x : V) (_ : x ∈ R) : 0 ≤ plantKernel p R b r w v * g x (v x) :=
        mul_nonneg (hpos v) (hg x _)
      split
      · rename_i hb
        rcases (hpos v).eq_or_lt with he | hk
        · exact he.symm.trans_le (sum_nonneg hn)
        obtain ⟨T,hT,hbad,hN⟩ := hb
        obtain ⟨x,hx⟩ := card_eq_one.mp hN
        have hm : x ∈ T ∩ R := by rw [hx]; exact mem_singleton_self _
        have hnew : ¬gridSurvives I E h D H U (Function.update w x (v x)) := by
          intro hs
          apply hbad
          refine gridSurvives_restrict hT ?_ hs
          intro u hu
          by_cases he : u = x
          · subst u
            exact Function.update_self _ _ _
          rw [Function.update_of_ne he]
          apply (plantKernel_outside hk _).symm
          intro hur
          have hu' := mem_inter.mpr ⟨hu,hur⟩
          rw [hx] at hu'
          exact he (mem_singleton.mp hu')
        apply le_trans _ (single_le_sum hn (mem_inter.mp hm).2)
        simp [g,hnew]
      · exact sum_nonneg hn
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro x hx
      have hle := plantKernel_three hp hp' R b r w hx (g x) (hg x)
      simpa only [g, gridRisk, mul_ite, mul_one, mul_zero] using hle

end
end Erdos77Bounds

#print axioms Erdos77Bounds.plant_single_failure
