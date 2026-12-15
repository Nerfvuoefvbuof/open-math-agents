import Canonical
import Obligations

/-!
# Restricting the single-map estimate to priority-minimal leaves

The upper bound below can keep only the outcomes with an anchored,
linear witness surviving priority minimization. It can discard the other
restrictions from the definition of traceLoss.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H m : ℕ)
  (S : Finset V) (v : V)

def canonicalLoss (s : ℕ) (o : Draw V × Priorities V ι) : ℝ :=
  let y := o.1
  let J := canonicalFamily (allowedCliques I E S) E y.1 (drawWeight y) 1 (leafRank o.2)
  if survives I E h (guardOn I E D H) (S.erase v) y ∧
      ∃ i b P, LinearTrace J E y.1 (drawWeight y) 1 i b s P ∧ P ⊆ S ∧ v ∈ P ∧
        P.card = 1+s*(m-1) ∧ (s < h → ∀ x ∈ E i, y.1 x = b → 1 < drawWeight y x)
  then drawMass p y / Fintype.card (Priorities V ι) else 0

theorem priority_reduction (hp : 0 < p) (hp' : p < 1)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 1 ≤ m) (hD : D ≤ m) (hh : 1 < h)
    {s : ℕ} (hs : s ≤ H) (o : Draw V × Priorities V ι) :
    withPriority (Priorities V ι) (traceLoss I E h p (guardOn I E D H) S v s) o ≤
      canonicalLoss I E p h D H m S v s o := by
  unfold withPriority traceLoss
  split
  · rename_i ha
    obtain ⟨hok, hguard, ht⟩ := ha
    have hw := ht.canonical hok hm he hD hh hguard.1 hguard.2 hs (leafRank o.2)
    simp only [canonicalLoss, if_pos (And.intro hok hw)]
    exact le_rfl
  · rw [zero_div]
    have hpos := drawMass_pos hp hp' o.1
    simp only [canonicalLoss]
    split
    · exact div_nonneg hpos.le (by positivity)
    · exact le_rfl

def canonicalEstimate (b : ℝ) : Prop :=
  ∀ S : Finset V, (∀ T ⊂ S, stableOn (scaleZ m) (guardedMass I E p h D H) T) →
    ∀ v ∈ S, ∀ i ∈ range H, ∃ code : (Draw V × Priorities V ι) →
      Equiv.Perm (Fin (i+1)) → Pointing (i+1),
      ∀ f, labelledMass (canonicalLoss I E p h D H m S v (i+1)) code f ≤
        perPoint m b (g b) (i+1) f * guardedMass I E p h D H (S.erase v)

theorem pointed_of_canonical {b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 1 ≤ m) (hD : D ≤ m) (hh : 1 < h)
    (hc : canonicalEstimate I E p h D H m b) :
    pointedEstimate I E p h D H m b := by
  intro S ih v hv i hi
  obtain ⟨code,hcode⟩ := hc S ih v hv i hi
  refine ⟨code,fun f => le_trans ?_ (hcode f)⟩
  unfold labelledMass
  exact sum_le_sum fun _ _ => sum_le_sum fun o _ =>
    priority_reduction I E p h D H m S v hp hp' he hm hD hh (mem_range.mp hi) o

end
end Erdos77Bounds

#print axioms Erdos77Bounds.priority_reduction
#print axioms Erdos77Bounds.pointed_of_canonical
