import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deletion induction and the tree-size cutoff

Q S represents the mass surviving constraints whose support is contained in S.
Only the deletion inequalities on proper subsets are available during a step.
-/

open Finset Real
namespace Erdos77Bounds

variable {V : Type*} [DecidableEq V]

def stableOn (z : ℝ) (Q : Finset V → ℝ) (S : Finset V) : Prop :=
  0 < Q S ∧ ∀ v ∈ S, Q (S.erase v) ≤ z * Q S

theorem deletion_induction {z δ : ℝ} (hz : 0 < z) (hδ : 1 ≤ z * (1-δ))
    {Q : Finset V → ℝ} (h₀ : 0 < Q ∅)
    (hloss : ∀ S : Finset V, (∀ T ⊂ S, stableOn z Q T) →
      ∀ v ∈ S, Q (S.erase v) - Q S ≤ δ * Q (S.erase v)) :
    ∀ S : Finset V, stableOn z Q S := by
  apply Finset.strongInduction
  intro S ih
  have h (v : V) (hv : v ∈ S) : 0 < Q (S.erase v) ∧ Q (S.erase v) ≤ z * Q S := by
    have ht := (ih _ (erase_ssubset hv)).1
    refine ⟨ht, ?_⟩
    calc
      _ = 1 * Q (S.erase v) := (one_mul _).symm
      _ ≤ z * (1-δ) * Q (S.erase v) := mul_le_mul_of_nonneg_right hδ ht.le
      _ ≤ z * Q S := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hz.le
        linarith [hloss S ih v hv]
  refine ⟨?_, fun v hv => (h v hv).2⟩
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · rwa [he]
  · exact pos_of_mul_pos_right ((h v hv).1.trans_le (h v hv).2) hz.le

/-- Delete any number of coordinates while remaining inside a fixed set. -/
theorem deletion_many {z : ℝ} (hz : 0 < z) (Q : Finset V → ℝ)
    (U : Finset V) (hs : ∀ T ⊆ U, stableOn z Q T)
    {A : Finset V} (ha : A ⊆ U) : Q (U \ A) ≤ z ^ A.card * Q U := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert v A hv ih =>
    have ht : A ⊆ U := (insert_subset_iff.mp ha).2
    have hmem : v ∈ U \ A := mem_sdiff.mpr ⟨ha (mem_insert_self _ _),hv⟩
    have hid : U \ insert v A = (U \ A).erase v := by
      ext x
      simp only [mem_erase, mem_sdiff, mem_insert]
      tauto
    rw [hid, card_insert_of_notMem hv, pow_succ', mul_assoc]
    exact ((hs _ sdiff_subset).2 v hmem).trans (mul_le_mul_of_nonneg_left (ih ht) hz.le)

noncomputable def scaleZ (m : ℝ) := exp (1/m^2)

theorem scaleZ_slack {m : ℝ} (hm : 20 ≤ m) :
    1 ≤ scaleZ m * (1-9/m^3) := by
  have hp : 0 < m := by linarith
  have h1 : 0 ≤ 1-9/m^3 := by
    field_simp
    nlinarith [show (20 : ℝ)^3 ≤ m^3 from by gcongr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (1 / m^2)) h1)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ m-20 by linarith) (sq_nonneg m)]

/-- Large trees have a geometric penalty, small trees have the extra
weight restriction at their root. -/
noncomputable def rootFactor (m r : ℝ) (s : ℕ) : ℝ :=
  if r^s ≤ 1 / m^5 then 1 else 1 / m^5

theorem rootFactor_nonneg (m r : ℝ) (hm : 0 < m) (s : ℕ) :
    0 ≤ rootFactor m r s := by unfold rootFactor; split <;> positivity

theorem rootFactor_le {m r : ℝ} (hm : 0 < m)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (s : ℕ) :
    rootFactor m r s * r^s ≤ 1 / m^5 := by
  unfold rootFactor
  split
  · rename_i h
    simpa only [one_mul] using h
  · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr hr')

theorem cost_sum {m r : ℝ} (hm : 20 ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (H : ℕ) (hH : (H : ℝ) ≤ m) (cost : ℕ → ℝ)
    (hcost : ∀ s : ℕ, 1 ≤ s → s ≤ H → cost s ≤ 8*s * (rootFactor m r s * r^s)) :
    1 / m^4 + ∑ i ∈ range H, cost (i+1) ≤ 9 / m^3 := by
  have hp : 0 < m := by linarith
  have hh : ∑ i ∈ range H, cost (i+1) ≤ ∑ _i ∈ range H, 8*m * (1/m^5) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    refine (hcost _ (by omega) h).trans ?_
    have hi' : ((i+1 : ℕ) : ℝ) ≤ m := le_trans (by exact_mod_cast h : ((i+1 : ℕ) : ℝ) ≤ H) hH
    exact (mul_le_mul_of_nonneg_left (rootFactor_le hp hr hr' (i+1))
      (by positivity : (0 : ℝ) ≤ 8 * ((i+1 : ℕ) : ℝ))).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  apply le_trans (add_le_add (le_refl _) (hh.trans (mul_le_mul_of_nonneg_right hH (by positivity))))
  field_simp
  linarith

end Erdos77Bounds

#print axioms Erdos77Bounds.deletion_induction
#print axioms Erdos77Bounds.deletion_many
#print axioms Erdos77Bounds.cost_sum
