import WeightedPlacements
import PriorityCharge

/-!
# From the probability of a fixed placement to the pointed estimate

The right hand side keeps the restricted degree at each eligible leaf.
All abstract parent functions are allowed when counting. A disconnected
function receives no mass, by the connectivity of any realizing trace.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι] [Fintype ι]
    (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H m : ℕ)
    {s : ℕ}

def jointMass (S : Finset V) (v : V) (label : ι → ι → V)
    (f : Pointing (s+1)) (φ : Fin (s+1) → ι) : ℝ :=
  ∑ y, if rawPresented I E h D H S v f φ y then
    drawMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
      (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card
    else 0

def placementCost (m s : ℕ) (b Q : ℝ) : ℝ :=
  4 * rootFactor m (mapRate b (g b)) (s+1) * Q /
    (((2:ℝ)^(m-1))^(s+1) * (m:ℝ)^s)

/-- The remaining local probability estimate, with the placement fixed. -/
def placementEstimate (b : ℝ) : Prop :=
  ∀ S : Finset V, (∀ T ⊂ S, stableOn (scaleZ m) (guardedMass I E p h D H) T) →
  ∀ v ∈ S, ∀ s ∈ range H, ∀ f : Pointing (s+1), connectedCode f →
  ∀ (label : ι → ι → V),
    (∀ i ∈ I, ∀ j ∈ I, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j) →
  ∀ φ ∈ placements (allowedCliques I E S) E v f,
    jointMass I E p h D H S v label f φ ≤
      placementCost m s b (guardedMass I E p h D H (S.erase v)) *
        ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
          leafWeight (allowedCliques I E S) E m (leafLabel label f φ a)

theorem cancel_placement_cost {m : ℕ} (hm : 0 < m) (f : Pointing (s+1)) (b Q : ℝ) :
    placementCost m s b Q *
      (b * (2:ℝ)^(m-1) * (m * (b * (2:ℝ)^(m-1)))^s *
        (2 * (g b)^leafCount f.2.2)) = perPoint m b (g b) (s+1) f * Q := by
  have hm' : 0 < (m:ℝ) := by positivity
  unfold placementCost perPoint
  rw [pow_succ, pow_succ b]
  simp only [mul_pow]
  field_simp
  ring

variable {p h D H m} {b : ℝ}

set_option maxHeartbeats 500000 in
theorem pointed_of_placement (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hb1 : b < 0.4)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 2 ≤ m) (hD : D ≤ m) (hh : 1 < h)
    (hd : ∀ u, ((I.filter fun i => u ∈ E i).card : ℝ) ≤ b * (2:ℝ)^(m-1))
    (ht : placementEstimate I E p h D H m b) :
    pointedEstimate I E p h D H m b := by
  apply pointed_of_canonical I E p h D H m hp hp1 he (by omega) hD hh
  intro S ih v hv s hs
  let A := allowedCliques I E S
  let Q := guardedMass I E p h D H (S.erase v)
  have hQ : 0 < Q := (ih _ (erase_ssubset hv)).1
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hroot := rootFactor_nonneg m (mapRate b (g b)) hm' (s+1)
  have hρ := g_nonneg b
  have he' (i) (hi : i ∈ I) : 2 ≤ (E i).card := hm.trans (he i hi).ge
  obtain ⟨code,hcode⟩ := canonical_charge I E h D H S v (m := m) he' hp hp1 s
  refine ⟨code,fun f => (hcode f).trans ?_⟩
  by_cases hc : connectedCode f
  · let label := fun i j => if hz : (E i ∩ E j).Nonempty then hz.choose else v
    have hl (i j) (hz : (E i ∩ E j).Nonempty) : label i j ∈ E i ∩ E j := by
      simp only [label, dif_pos hz, hz.choose_spec]
    have hd' (u) : ((A.filter fun i => u ∈ E i).card : ℝ) ≤ b * (2:ℝ)^(m-1) := by
      apply le_trans _ (hd u)
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hw := weighted_placements A E v f label hc
      (fun i hi => (he i (mem_filter.mp hi).1).le) (fun i _ j _ => hl i j) hb hb1 hd'
    have hcost : 0 ≤ placementCost m s b Q := by
      unfold placementCost
      positivity
    rw [← cancel_placement_cost (by omega : 0 < m) f b Q]
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hcost)
    rw [mul_sum]
    apply sum_le_sum
    intro φ hφ
    exact (priority_charge I E h D H S v label (fun i _ j _ => hl i j) hp hp1 f φ).trans
      (ht S ih v hv s hs f hc label (fun i _ j _ => hl i j) φ hφ)
  · have hz (φ : Fin (s+1) → ι) (o : Observation V ι) :
        ¬ presented I E h D H S v f φ o := by
      rintro ⟨_,_,_,_,T,_,hr,ht,_⟩
      apply hc
      unfold connectedCode
      rw [← hr,← ht]
      exact T.connected
    simp only [if_neg (hz _ _),sum_const_zero]
    change 0 ≤ perPoint m b (g b) (s+1) f * Q
    unfold perPoint
    positivity

end
end Erdos77Bounds

#print axioms Erdos77Bounds.pointed_of_placement
