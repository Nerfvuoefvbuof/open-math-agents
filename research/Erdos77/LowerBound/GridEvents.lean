import GridWitness
import ProductBlock

/-!
# Minimal failures as finite product events

Only minimal failures are counted as events, so every coordinate of a
triggered support belongs to a small connected family of dangerous cliques.
Deleting all events touching a block amounts to deleting the block from
the active set. This identifies the product and outside masses and yields
the deletion inequality used by the product block estimate.
-/

namespace Erdos77Bounds
open Finset Classical Function
noncomputable section

variable {V ι : Type*} [DecidableEq V] {M t : ℕ} {p z : ℝ}

abbrev GridSupport (U : Finset V) (H m : ℕ) :=
  {T : Finset V // T ⊆ U ∧ T.card ≤ H*m}

variable (I : Finset ι) (E : ι → Finset V) (h D H m : ℕ) (U : Finset V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < M)

def gridEvents : SupportedEvents (Grid V M) V (GridSupport U H m) (GridCoord M) where
  support T := T.1
  forbidden T w := gridMinimal I E h D H T.1 w
  update w u d := Function.update w u d
  weight _ d := gridAtom p d
  weight_nonneg _ d := gridAtom_nonneg hp hp' d
  weight_total _ := gridAtom_total p hm
  L := (↑(H*m) : ℝ)
  L_nonneg := by positivity
  support_bound T := by exact_mod_cast T.2.2

local notation "A" => gridEvents I E h D H m U hp hp' hm

theorem gridEvents_local (T : GridSupport U H m) (y y' : Grid V M)
    (hy : ∀ v ∈ (A).support T, y v = y' v) : (A).forbidden T y ↔ (A).forbidden T y' :=
  gridMinimal_local hy

variable (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H) (he : ∀ i ∈ I, (E i).card ≤ m)

include h₂ hH he

private theorem gridEvents_clear_on {P : Finset V} (hP : P ⊆ U) (y : Grid V M) :
    (∀ T, (A).support T ⊆ P → ¬ (A).forbidden T y) ↔ gridSurvives I E h D H P y := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨T,hT,ht⟩ := gridMinimal_exists hb
    exact h ⟨T,hT.trans hP, ht.card_le h₂ hH he⟩ hT ht
  · intro hs T hT ht
    exact ht.1 (gridSurvives_restrict hT (fun _ _ => rfl) hs)

theorem gridEvents_allClear (y : Grid V M) :
    (A).allClear y ↔ gridSurvives I E h D H U y := by
  rw [← gridEvents_clear_on I E h D H m U hp hp' hm h₂ hH he Subset.rfl]
  exact ⟨fun h T _ => h T, fun h T => h T T.2.1⟩

theorem gridEvents_outsideClear (x : Fin t → V) (y : Grid V M) :
    (A).outsideClear x y ↔ gridSurvives I E h D H (U \ univ.image x) y := by
  rw [← gridEvents_clear_on I E h D H m U hp hp' hm h₂ hH he sdiff_subset]
  constructor
  · intro h T hT
    apply h T
    intro i hi
    exact (mem_sdiff.mp (hT hi)).2 (mem_image_of_mem x (mem_univ i))
  · intro h T hT
    apply h T
    intro v hv
    refine mem_sdiff.mpr ⟨T.2.1 hv, ?_⟩
    rintro hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact hT i hv

theorem gridEvents_triggers {y : Grid V M} (hs : gridSurvives I E h D H U y)
    (u : V) (d : GridCoord M) :
    (A).triggers y u d ↔ ¬gridSurvives I E h D H U (Function.update y u d) := by
  constructor
  · rintro ⟨T,_,hb⟩ hnew
    exact (gridEvents_allClear I E h D H m U hp hp' hm h₂ hH he _).mpr hnew T hb
  · intro hb
    obtain ⟨T,hT,ht⟩ := gridMinimal_exists hb
    refine ⟨⟨T,hT,ht.card_le h₂ hH he⟩,?_,ht⟩
    change u ∈ T
    by_contra hn
    apply ht.1
    refine gridSurvives_restrict hT ?_ hs
    intro v hv
    exact (Function.update_of_ne (show v ≠ u from fun h => hn (h ▸ hv)) _ _).symm

variable [Fintype V]

theorem gridEvents_productQ : (A).productQ = gridGuardedMass I E p h D H M U := by
  unfold SupportedEvents.productQ SupportedEvents.clearMass gridGuardedMass gridProb
  apply sum_congr rfl
  intro y _
  rw [gridEvents_allClear I E h D H m U hp hp' hm h₂ hH he]
  rfl

theorem gridEvents_outsideQ (x : Fin t → V) :
    (A).outsideQ x = gridGuardedMass I E p h D H M (U \ univ.image x) := by
  unfold SupportedEvents.outsideQ gridGuardedMass gridProb
  apply sum_congr rfl
  intro y _
  rw [gridEvents_outsideClear I E h D H m U hp hp' hm h₂ hH he]
  rfl

theorem gridEvents_deletion (hz : 1 ≤ z)
    (hs : ∀ T ⊆ U, stableOn z (gridGuardedMass I E p h D H M) T) (x : Fin t → V) :
    (A).outsideQ x ≤ z^t * (A).productQ := by
  rw [gridEvents_outsideQ I E h D H m U hp hp' hm h₂ hH he,
    gridEvents_productQ I E h D H m U hp hp' hm h₂ hH he]
  have hEq : U \ (U ∩ univ.image x) = U \ univ.image x := by
    ext v
    simp only [mem_sdiff,mem_inter]
    tauto
  have hn : (U ∩ univ.image x).card ≤ t := by
    exact (card_le_card inter_subset_right).trans
      (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
  have hd := deletion_many (zero_lt_one.trans_le hz) _ U hs
    (show U ∩ univ.image x ⊆ U from inter_subset_left)
  rw [hEq] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hn) (hs _ Subset.rfl).1.le)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridEvents_local
#print axioms Erdos77Bounds.gridEvents_triggers
#print axioms Erdos77Bounds.gridEvents_deletion
