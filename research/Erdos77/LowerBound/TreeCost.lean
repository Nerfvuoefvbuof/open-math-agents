import TreeCount
import Threshold
import Avoidance

/-!
# From a weighted sum over parent maps to positive survival

With a distinguished node containing a given variable, there are at most s
choices for the root and s choices for the distinguished node. Division by
s! leaves s/(s-1)! in the bound. The remaining constant 8 allows for one
exempt leaf and uniform errors in the estimate for each embedded tree.
-/

namespace Erdos77Bounds
open Finset Real

noncomputable def treeCost (m b ρ : ℝ) (s : ℕ) : ℝ :=
  8 * s * (rootFactor m (mapRate b ρ) s *
    (b^s * ((∑ f : Fin (s-1) → Fin s, ρ ^ leafCount f) / ((s-1).factorial : ℝ))))

theorem mapRate_nonneg {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ) : 0 ≤ mapRate b ρ := by
  have hh : 0 ≤ exp 0.967 - 1 + ρ := by linarith [add_one_le_exp 0.967]
  unfold mapRate
  positivity

theorem treeCost_le {m b ρ : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) (s : ℕ) (hs : 1 ≤ s) :
    treeCost m b ρ s ≤ 8*s * (rootFactor m (mapRate b ρ) s * mapRate b ρ ^ s) := by
  unfold treeCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (rootFactor_nonneg _ _ hm _)
  unfold mapRate
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : (0 : ℝ) < (s-1).factorial := by positivity
  apply (div_le_iff₀ hp).mpr
  have hh : 0 ≤ exp 0.967 - 1 + ρ := by linarith [add_one_le_exp 0.967]
  apply (weighted_parent_maps_le hs hρ (by norm_num : (0:ℝ) < 0.967)).trans
  rw [mul_comm _ ((Nat.factorial (s-1) : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le (by norm_num)) (by positivity)

variable {V : Type*} [DecidableEq V]

/-- The local counting estimate required from the forbidden events. -/
def localEstimate (m b ρ : ℝ) (H : ℕ) (Q : Finset V → ℝ) : Prop :=
  ∀ S : Finset V, (∀ T ⊂ S, stableOn (scaleZ m) Q T) →
    ∀ v ∈ S, Q (S.erase v) - Q S ≤
      (1/m^4 + ∑ i ∈ range H, treeCost m b ρ (i+1)) * Q (S.erase v)

theorem tree_survival {m b ρ : ℝ} (hm : 20 ≤ m) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hr : mapRate b ρ < 1) {H : ℕ} (hH : (H : ℝ) ≤ m)
    {Q : Finset V → ℝ} (h₀ : 0 < Q ∅) (he : localEstimate m b ρ H Q) :
    ∀ S : Finset V, stableOn (scaleZ m) Q S := by
  apply deletion_induction (exp_pos _) (scaleZ_slack hm) h₀
  intro S ih v hv
  have ht := (ih _ (erase_ssubset hv)).1
  apply (he S ih v hv).trans
  apply mul_le_mul_of_nonneg_right _ ht.le
  exact cost_sum hm (mapRate_nonneg hb hρ) hr.le H hH _
    (fun s hs _ => treeCost_le (by linarith) hb hρ s hs)

end Erdos77Bounds

#print axioms Erdos77Bounds.tree_survival
