import PlacementBound

/-!
# Combining the numerical costs of a placement

Delete the support from the background event and account for the
resulting change of mass. Then combine the four exponential factors and
cancel the factor of two for the root colour.
-/

namespace Erdos77Bounds

open Real Finset

theorem cost_cancel {m H s : ℕ} {b Q Q' W : ℝ} (hm : 2 ≤ m)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hQ' : Q' ≤ Real.exp ((H:ℝ)/m) * Q)
    (hc : Real.exp (1/10 + 2 * (H:ℝ) / m +
      (H:ℝ)*(1/(m:ℝ)^2 + 20/(m:ℝ)) + (H:ℝ)/m) ≤ 4) :
    Real.exp (1/10) * Q' *
        (2 * (rootFactor m (mapRate b (g b)) (s+1) * Real.exp (2*(H:ℝ)/m) /
          (2 * ((2:ℝ)^(m-1))^(s+1) * (m:ℝ)^s) *
          (Real.exp ((H:ℝ) * (1/(m:ℝ)^2 + 20/(m:ℝ))) * W))) ≤
      placementCost m s b Q * W := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hroot := rootFactor_nonneg m (mapRate b (g b)) hm' (s+1)
  let R := rootFactor m (mapRate b (g b)) (s+1)
  have hR : 0 ≤ R := hroot
  let T := R * Q / (((2:ℝ)^(m-1))^(s+1) * (m:ℝ)^s) * W
  have hT : 0 ≤ T := by unfold T; positivity
  calc
    _ ≤ Real.exp (1/10) * (Real.exp ((H:ℝ)/m) * Q) *
        (2 * (R * Real.exp (2*(H:ℝ)/m) /
          (2 * ((2:ℝ)^(m-1))^(s+1) * (m:ℝ)^s) *
          (Real.exp ((H:ℝ) * (1/(m:ℝ)^2 + 20/(m:ℝ))) * W))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ' (Real.exp_pos _).le) (by positivity)
    _ = Real.exp (1/10 + 2 * (H:ℝ) / m +
          (H:ℝ)*(1/(m:ℝ)^2 + 20/(m:ℝ)) + (H:ℝ)/m) * T := by
      unfold T
      simp only [Real.exp_add]
      ring
    _ ≤ 4 * T := mul_le_mul_of_nonneg_right hc hT
    _ = _ := by unfold T R placementCost; ring

theorem guarded_cost_delete {V ι : Type*} [Fintype V] [DecidableEq V]
    {I : Finset ι} {E : ι → Finset V} {p : ℝ} {h D H m : ℕ}
    {S P : Finset V} {v : V}
    (hv : v ∈ S) (hvP : v ∈ P) (hP : P.card ≤ H*m) (hm : 2 ≤ m)
    (ih : ∀ T ⊂ S, stableOn (scaleZ m) (guardedMass I E p h D H) T) :
    guardedMass I E p h D H (S \ P) ≤
      Real.exp ((H:ℝ)/m) * guardedMass I E p h D H (S.erase v) := by
  let U := S.erase v
  let A := P ∩ U
  let Q := guardedMass I E p h D H
  have hs : ∀ T ⊆ U, stableOn (scaleZ m) Q T := by
    intro T hT
    apply ih
    exact ⟨hT.trans (erase_subset _ _), fun he => (notMem_erase v S) (hT (he hv))⟩
  have hdel := deletion_many (z := scaleZ m) (Real.exp_pos _) Q U hs
    (show A ⊆ U from inter_subset_right)
  have he : U \ A = S \ P := by
    ext x
    simp only [U, A, mem_sdiff, mem_inter, mem_erase]
    constructor
    · exact fun ⟨hu,hn⟩ => ⟨hu.2,fun hp => hn ⟨hp,hu⟩⟩
    · rintro ⟨hx,hxp⟩
      exact ⟨⟨fun e => hxp (e.symm ▸ hvP),hx⟩,fun h' => hxp h'.1⟩
  have hcard : (A.card:ℝ) ≤ (H:ℝ)*m := by
    exact_mod_cast (card_le_card (show A ⊆ P from inter_subset_left)).trans hP
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [he] at hdel
  apply hdel.trans
  apply mul_le_mul_of_nonneg_right _ (hs U (Subset.refl U)).1.le
  rw [scaleZ, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (H:ℝ) * m * (1/(m:ℝ)^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

end Erdos77Bounds

#print axioms Erdos77Bounds.cost_cancel
#print axioms Erdos77Bounds.guarded_cost_delete
