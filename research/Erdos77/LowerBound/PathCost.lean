import PathFamily
import GridDanger
import PathBudget
import RiskSum

/-!
# Probability of a planted path

The last step of the path pays the codegree, and the other steps pay
the ordinary degree. The outside coordinates of a fixed path can be
charged under any measure satisfying the local danger bound.
-/

namespace Erdos77Bounds
open Finset Real Classical

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {M : ℕ}

def pathDanger (I : Finset ι) (E : ι → Finset V) (R U : Finset V)
    (m H : ℕ) (y : Grid V M) : Prop :=
  ∃ s ∈ Icc 2 H, ∃ J ∈ pathFamily I E R m s, J.biUnion E \ R ⊆ U ∧ canPlantDanger E J R y

theorem path_cost (I : Finset ι) (E : ι → Finset V) (R U : Finset V)
    {m H d c : ℕ} {δ p : ℝ} (μ : Grid V M → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (hp : 0 ≤ p) (hm : 2 ≤ m) (heq : p = 10 * Real.log m / m)
    (hH : H ≤ m) (hR : R.card ≤ m)
    (he : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hc : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ c)
    (hd' : (d:ℝ)/2^m ≤ 1) (hc' : (c:ℝ) ≤ d*δ) (hδ : 0 ≤ δ)
    (hcost : ∀ J : Finset ι, J.biUnion E \ R ⊆ U →
      let W := J.biUnion E \ R
      (∑ y, if canPlantDanger E J R y then μ y else 0) ≤
        exp H * exp (2/(m:ℝ)^2)^W.card * 2^J.card * ((1+p)/2)^W.card) :
    (∑ y, if pathDanger I E R U m H y then μ y else 0) ≤
      exp H * 9 * m * δ * (8 * (m:ℝ)^11)^H := by
  let B (J : Finset ι) (y : Grid V M) := J.biUnion E \ R ⊆ U ∧ canPlantDanger E J R y
  let A (s : ℕ) (y : Grid V M) := ∃ J ∈ pathFamily I E R m s, B J y
  refine le_trans (risk_union (A := pathDanger I E R U m H) hμ (Icc 2 H) A _ (fun _ hy => hy) ?_)
    (path_sum_cost hm hδ H)
  intro s hs
  obtain ⟨hs₀,hs₁⟩ := mem_Icc.mp hs
  refine le_trans (risk_union (A := A s) hμ (pathFamily I E R m s) B
    (fun _ => exp H * 8 * (8 * (m:ℝ)^10 / 2^m)^s) (fun _ hy => hy) ?_) ?_
  · intro J hJ
    unfold riskMass
    by_cases hu : J.biUnion E \ R ⊆ U
    · obtain ⟨_,hcard,hlo,hhi⟩ := pathFamily_spec hJ
      have h := hcost J hu
      dsimp only at h
      rw [hcard] at h
      simp only [B,hu,true_and]
      exact h.trans (path_support_cost hm (hs₁.trans hH) hlo hhi heq hp H)
    · simp only [B,hu,false_and,if_false,sum_const_zero]
      positivity
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pathFamily_card he hd hc hR s))
      (by positivity)).trans (path_count_cost hs₀ hd' hc' hδ H)

end Erdos77Bounds

#print axioms Erdos77Bounds.path_cost
