import GridSingle

/-!
# Classifying a failure created by planting

An old survivor can newly fail only through a support that meets the
redrawn block. A minimal multiple-hit failure either has a connected
family with all intersections of size at most one, or is exactly the
union of two dangerous cliques with a larger intersection.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] {M : ℕ} {p : ℝ}
  {I : Finset ι} {E : ι → Finset V} {h D H : ℕ}
  {R T U : Finset V} {y w v : Grid V M} {b : Bool} {r : Fin M}

def linearDanger (I : Finset ι) (E : ι → Finset V) (H : ℕ)
    (T : Finset V) (y : Grid V M) : Prop :=
  ∃ J, DangerCluster I E (gridColor y) (gridWeight y) J ∧ J.card ≤ H ∧ T = J.biUnion E ∧
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (E i ∩ E j).card ≤ 1

def doubleDanger (I : Finset ι) (E : ι → Finset V) (T : Finset V) (y : Grid V M) : Prop :=
  ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ (∃ a, Dangerous E (gridColor y) (gridWeight y) 1 i a) ∧
    (∃ b, Dangerous E (gridColor y) (gridWeight y) 1 j b) ∧
    2 ≤ (E i ∩ E j).card ∧ T = E i ∪ E j

theorem gridMinimal.split (hb : gridMinimal I E h D H T y)
    (hinj : Set.InjOn E (↑I : Set ι)) (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H) :
    linearDanger I E H T y ∨ doubleDanger I E T y := by
  obtain ⟨J,hJ,hN,hT⟩ := hb.cluster h₂ hH
  by_cases hp : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (E i ∩ E j).card ≤ 1
  · exact .inl ⟨J,hJ,hN,hT,hp⟩
  push Not at hp
  obtain ⟨i,hi,j,hj,hne,hcard⟩ := hp
  have hne' : E i ≠ E j := fun he => hne (hinj (hJ.valid hi) (hJ.valid hj) he)
  have hc : 2 ≤ (E i ∩ E j).card := by omega
  exact .inr ⟨i,hJ.valid hi,j,hJ.valid hj,hne,hJ.danger i hi,hJ.danger j hj,hc,
    hb.cluster_pair hJ hT hi hj hne' hc⟩

variable [Fintype V]

theorem plant_failure_cases (hK : 0 < plantKernel p R b r w v)
    (hs : gridSurvives I E h D H U w) (hb : ¬gridSurvives I E h D H U v)
    (hinj : Set.InjOn E (↑I : Set ι)) (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H) :
    (∃ T ⊆ U, ¬gridSurvives I E h D H T v ∧ (T ∩ R).card = 1) ∨
    ∃ T ⊆ U, gridMinimal I E h D H T v ∧ 2 ≤ (T ∩ R).card ∧
      (linearDanger I E H T v ∨ doubleDanger I E T v) := by
  obtain ⟨T,hT,ht⟩ := gridMinimal_exists hb
  have hhit : (T ∩ R).Nonempty := by
    by_contra hn
    apply ht.1
    refine gridSurvives_restrict hT ?_ hs
    intro x hx
    exact (plantKernel_outside hK (fun hr => hn ⟨x,mem_inter.mpr ⟨hx,hr⟩⟩)).symm
  by_cases hc : (T ∩ R).card = 1
  · exact .inl ⟨T,hT,ht.1,hc⟩
  have hpos := card_pos.mpr hhit
  exact .inr ⟨T,hT,ht,by omega,ht.split hinj h₂ hH⟩

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridMinimal.split
#print axioms Erdos77Bounds.plant_failure_cases
