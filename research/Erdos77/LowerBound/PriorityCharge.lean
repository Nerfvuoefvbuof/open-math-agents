import PriorityJoint
import Shapes

/-!
# Averaging the priorities of a fixed labelled placement

For a fixed draw retain the ordinary witness conditions, and bound
the fraction of permutations admitting a priority-minimal realization
by a product of reciprocal numbers of successful leaf explanations.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (I : Finset ι) (E : ι → Finset V) (h D H : ℕ) (S : Finset V) (v : V)
  {s : ℕ}

/-- The non-priority part of a presentation. -/
def rawPresented (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (y : Draw V) : Prop :=
  survives I E h (guardOn I E D H) (S.erase v) y ∧
  ∃ i b P, ∃ T : EncodedTrace (Fin (s+1)) (allowedCliques I E S) E y.1 (drawWeight y) 1 i b P,
    T.φ = φ ∧ T.root = f.1 ∧ T.par = decodeParent f ∧
    (s+1 < h → ∀ x ∈ E i, y.1 x = b → 1 < drawWeight y x)

/-- Include the displayed leaf in the count of eligible explanations. -/
def successfulLeaves (y : Draw V) (x : V) : Finset ι :=
  (allowedCliques I E S).filter fun i =>
    LeafChoice (allowedCliques I E S) E y.1 (drawWeight y) 1 i x

def leafLabel (label : ι → ι → V) (f : Pointing (s+1)) (φ : Fin (s+1) → ι)
    (a : Fin (s+1)) : V :=
  label (φ a) (φ (decodeParent f a))

variable (label : ι → ι → V)
  (hlab : ∀ i ∈ I, ∀ j ∈ I, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j)

omit [DecidableEq ι] in
theorem presented_raw (f : Pointing (s+1)) (φ : Fin (s+1) → ι)
    (y : Draw V) (π : Priorities V ι) (ho : presented I E h D H S v f φ (y,π)) :
    rawPresented I E h D H S v f φ y := by
  obtain ⟨hs,i,b,P,T,hφ,hr,hp,ht⟩ := ho
  exact ⟨hs,i,b,P,T.enlarge canonicalFamily_subset,hφ,hr,hp,ht⟩

include hlab in
theorem presented_priorities (f : Pointing (s+1)) (φ : Fin (s+1) → ι)
    (y : Draw V) :
    (((univ : Finset (Priorities V ι)).filter fun π =>
        presented I E h D H S v f φ (y,π)).card : ℝ) / Fintype.card (Priorities V ι) ≤
      ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
        (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card := by
  apply priority_joint _ (leafLabel label f φ) φ (successfulLeaves I E S y)
  intro π hπ
  obtain ⟨_,_,i,b,P,T,hφ,hr,hp,_⟩ := mem_filter.mp hπ
  have hw := T.leaf_winners f.2.1 label (fun i hi j hj =>
    hlab i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
  dsimp only at hw
  rw [hφ, hr, hp] at hw
  refine ⟨hw.1, fun a ha => ?_⟩
  obtain ⟨hs,hmin⟩ := hw.2 a ha
  exact ⟨mem_filter.mpr ⟨hs.valid,hs⟩, fun j hj => hmin j (mem_filter.mp hj).2⟩

include hlab in
theorem priority_charge {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : Pointing (s+1)) (φ : Fin (s+1) → ι) :
    (∑ o, if presented I E h D H S v f φ o then obsMass p o else 0) ≤
      ∑ y, if rawPresented I E h D H S v f φ y then
        drawMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
          (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card
      else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun y _ => ?_
  by_cases hr : rawPresented I E h D H S v f φ y
  · rw [if_pos hr, ← sum_filter]
    simp only [obsMass, sum_const, nsmul_eq_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (presented_priorities I E h D H S v label hlab f φ y) (drawMass_pos hp hp1 y).le)
    exact le_of_eq (by ring)
  · rw [if_neg hr]
    apply le_of_eq
    exact sum_eq_zero fun π _ => if_neg fun ho => hr (presented_raw I E h D H S v f φ y π ho)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.presented_priorities
#print axioms Erdos77Bounds.priority_charge
