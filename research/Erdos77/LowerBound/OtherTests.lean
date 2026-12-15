import PlantSuppression
import Hazards

/-!
# Covering a different leaf test that becomes successful

A changed test must share a coordinate other than its label with the
planted block. Also, the witness prescribes the missing colour at its
label. Restoring those witness data makes the competitor monochromatic.
Large intersections are charged to neighbours of the planted clique.
For a single intersection, the changed coordinate and the label specify
a pair of distinct variables in the competitor.
-/

namespace Erdos77Bounds
open Finset Classical

variable {V ι α : Type*} [DecidableEq V] {M : ℕ} {I A : Finset ι}
  {E : ι → Finset V} {P S : Finset V} {L : Finset α} {u : α → V}
  {y w v : Grid V M}

theorem leafTest_distinct (i j : LeafTest A E P L u) (hne : j ≠ i)
    (hinj : Set.InjOn u (↑L : Set α)) : j.2.val ≠ i.2.val := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  intro he
  change j.val = i.val at he
  have hi : E i.val ∩ P = {u a} := (mem_filter.mp i.property).2
  have hj : E j.val ∩ P = {u b} := (mem_filter.mp j.property).2
  rw [he, hi] at hj
  have hu : u a = u b := singleton_injective hj
  have hab : a = b := Subtype.ext (hinj a.property b.property hu)
  subst b
  have hji : j = i := Subtype.ext he
  subst j
  exact hne rfl

private theorem passing_oneRisk {R : Finset V}
    (j : LeafTest (allowedCliques I E S) E P L u)
    (hu : ∀ x ∈ L, u x ∈ P) (hoff : ∀ x, x ∉ R → v x = w x)
    (hpass : leafTestPass (allowedCliques I E S) E P L u y j v) :
    oneRisk E S P R j.2.val w := by
  obtain ⟨hj,hlabel⟩ := mem_filter.mp j.2.property
  have hmono (x : V) (hx : x ∈ E j.2.val) :
      gridColor (spliceGrid P y v) x = gridColor y (u j.1) := by
    by_cases hxp : x ∈ P
    · have he := (eq_singleton_iff_unique_mem.mp hlabel).2 x (mem_inter.mpr ⟨hx,hxp⟩)
      unfold gridColor spliceGrid
      rw [if_pos hxp,he]
    · have hne : x ≠ u j.1 := fun e => hxp (e.symm ▸ hu j.1 j.1.property)
      unfold gridColor spliceGrid
      rw [if_neg hxp]
      exact (hpass x (mem_erase.mpr ⟨hne,hx⟩)).1
  refine ⟨(mem_filter.mp hj).2, by rw [hlabel,card_singleton], spliceGrid P y v, ?_, ?_⟩
  · intro x hx
    have hxp : x ∉ P := fun h => hx (mem_union_left _ h)
    have hxr : x ∉ R := fun h => hx (mem_union_right _ h)
    exact (show spliceGrid P y v x = v x from if_neg hxp).trans (hoff _ hxr)
  · intro a ha
    obtain rfl := mem_singleton.mp ha
    exact ⟨gridColor y (u j.1),fun x hx _ => hmono x hx⟩

theorem other_cover [DecidableEq ι] (i j : LeafTest (allowedCliques I E S) E P L u)
    (hne : j ≠ i) (hinj : Set.InjOn u (↑L : Set α)) (hu : ∀ x ∈ L, u x ∈ P)
    (hoff : ∀ x, x ∉ leafTestBlock (allowedCliques I E S) E P L u i → v x = w x)
    (hpass : leafTestPass (allowedCliques I E S) E P L u y j v)
    (hold : ¬leafTestPass (allowedCliques I E S) E P L u y j w) :
    let R := leafTestBlock (allowedCliques I E S) E P L u i
    (∃ a ∈ neighbours I E i.2.val, oneRisk E S P R a w) ∨
      ∃ x ∈ R, ∃ z ∈ P, x ≠ z ∧
        ∃ a ∈ I.filter (fun a => x ∈ E a ∧ z ∈ E a),
          (E a ∩ R).card ≤ 1 ∧ oneRisk E S P R a w := by
  intro R
  obtain ⟨hj,hlabel⟩ := mem_filter.mp j.2.property
  have hjI := (mem_filter.mp hj).1
  have hrisk := passing_oneRisk j hu hoff hpass
  by_cases hsmall : (E j.2.val ∩ R).card ≤ 1
  · have hhit : ∃ x ∈ R, x ∈ leafTestBlock (allowedCliques I E S) E P L u j := by
      by_contra hn
      apply hold
      intro x hx
      have hxr : x ∉ R := fun h => hn ⟨x,h,hx⟩
      exact (hoff x hxr) ▸ hpass x hx
    obtain ⟨x,hx,hjx⟩ := hhit
    have hz : u j.1 ∈ E j.2.val := (mem_inter.mp (eq_singleton_iff_unique_mem.mp hlabel).1).1
    exact .inr ⟨x,hx,u j.1,hu _ j.1.property,(mem_erase.mp hjx).1,j.2.val,
      mem_filter.mpr ⟨hjI,(mem_erase.mp hjx).2,hz⟩,hsmall,hrisk⟩
  · have hsub : E j.2.val ∩ R ⊆ E i.2.val ∩ E j.2.val := by
      intro x hx
      obtain ⟨hjx,hix⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_erase.mp hix).2,hjx⟩
    have hN : 2 ≤ (E i.2.val ∩ E j.2.val).card :=
      (show 2 ≤ (E j.2.val ∩ R).card by omega).trans (card_le_card hsub)
    exact .inl ⟨j.2.val,mem_filter.mpr ⟨hjI,leafTest_distinct i j hne hinj,hN⟩,hrisk⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.other_cover
