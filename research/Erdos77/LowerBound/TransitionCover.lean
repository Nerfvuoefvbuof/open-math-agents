import HazardCover
import OtherTests
import HazardTotal

/-!
# Splitting the loss on a single planting transition

For a surviving input, loss means that the planted configuration
fails survival or some different leaf test newly passes. Only the
single-coordinate failure must be charged to the new configuration.
-/

namespace Erdos77Bounds
open Finset

variable {V ι α : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
  {I : Finset ι} {E : ι → Finset V} {h D H m M : ℕ} {p : ℝ}
  {S P : Finset V} {L : Finset α} {u : α → V}

theorem bad_transition (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H)
    (he : ∀ i ∈ I, (E i).card = m) (hinj : Set.InjOn E (↑I : Set ι))
    (hu : Set.InjOn u (↑L : Set α)) (huP : ∀ x ∈ L, u x ∈ P)
    (y : Grid V M) (i : LeafTest (allowedCliques I E S) E P L u) (w v : Grid V M)
    (hs : gridSurvives I E h D H (S \ P) w)
    (hk : 0 < leafTestKernel (allowedCliques I E S) E P L u p y i w v)
    (hbad : ¬plantGood (gridSurvives I E h D H (S \ P))
      (leafTestPass (allowedCliques I E S) E P L u y) i w v) :
    let R := leafTestBlock (allowedCliques I E S) E P L u i
    (∃ T ⊆ S \ P, ¬gridSurvives I E h D H T v ∧ (T ∩ R).card = 1) ∨
      hazard I E S P R i.2.val m H w := by
  intro R
  unfold leafTestKernel at hk
  have hoff (x : V) (hx : x ∉ R) : v x = w x := plantKernel_outside hk hx
  by_cases hv : gridSurvives I E h D H (S \ P) v
  · have hnew : ¬∀ j, j ≠ i → leafTestPass (allowedCliques I E S) E P L u y j v →
        leafTestPass (allowedCliques I E S) E P L u y j w := fun hn => hbad ⟨hv,hn⟩
    push Not at hnew
    obtain ⟨j,hne,hpass,hold⟩ := hnew
    exact .inr (.inl (.inl (other_cover i j hne hu huP hoff hpass hold)))
  rcases plant_failure_cases hk hs hv hinj h₂ hH with ha | ⟨T,hT,_,hcard,hf⟩
  · exact .inl ha
  obtain ⟨hi,hlabel⟩ := mem_filter.mp i.2.property
  have hi' : i.2.val ∈ I := (mem_filter.mp hi).1
  have hr : u i.1 ∈ E i.2.val ∩ P := (eq_singleton_iff_unique_mem.mp hlabel).1
  have hR : R ⊆ E i.2.val := erase_subset _ _
  rcases multiple_cover hi' hr hR hoff he ⟨T,hT,hcard,hf⟩ with hnear | hpair | hpath
  · exact .inr (.inl (.inl (.inl hnear)))
  · exact .inr (.inl (.inr hpair))
  · exact .inr (.inr hpath)

end Erdos77Bounds

#print axioms Erdos77Bounds.bad_transition
