import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff

/-!
# A finite cover for paths between two planted variables

At the starting step choose a hyperedge meeting R, then repeatedly
choose an intersecting hyperedge. The final hyperedge must meet both
its predecessor and R at different variables. Its cost is controlled
by the codegree.
-/

namespace Erdos77Bounds
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

private def pathNext (I : Finset ι) (E : ι → Finset V) (R : Finset V) : Finset ι :=
  R.biUnion fun x => I.filter fun i => x ∈ E i

private def pathLast (I : Finset ι) (E : ι → Finset V) (R : Finset V) (i : ι) : Finset ι :=
  R.biUnion fun x => (E i).biUnion fun z =>
    if x ≠ z then I.filter fun j => x ∈ E j ∧ z ∈ E j else ∅

private def pathGrow (I : Finset ι) (E : ι → Finset V) (R : Finset V) :
    ℕ → Finset (ι × Finset ι)
  | 0 => (pathNext I E R).image fun j => (j,{j})
  | t+1 => (pathGrow I E R t).biUnion fun a =>
      (pathNext I E (E a.1)).image fun j => (j,insert j a.2)

/-- Candidate sets of s hyperedges for a multiple hit on R. -/
def pathFamily (I : Finset ι) (E : ι → Finset V) (R : Finset V) (m s : ℕ) :
    Finset (Finset ι) :=
  (((pathGrow I E R (s-2)).biUnion fun a =>
    (pathLast I E R a.1).image fun j => insert j a.2).filter fun J =>
    2 ≤ s ∧ J ⊆ I ∧ J.card = s ∧ s*(m-2) ≤ (J.biUnion E \ R).card ∧
      (J.biUnion E \ R).card ≤ s*m)

variable {I J : Finset ι} {E : ι → Finset V} {R : Finset V}
  {i : ι} {m s d c n t : ℕ}

theorem pathFamily_spec (hj : J ∈ pathFamily I E R m s) :
    J ⊆ I ∧ J.card = s ∧ s*(m-2) ≤ (J.biUnion E \ R).card ∧
      (J.biUnion E \ R).card ≤ s*m :=
  (mem_filter.mp hj).2.2

private theorem pathNext_card (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hR : R.card ≤ m) : (pathNext I E R).card ≤ m*d :=
  (card_biUnion_le_card_mul _ _ _ fun x _ => hd x).trans (Nat.mul_le_mul_right _ hR)

private theorem pathLast_card (hm : ∀ i ∈ I, (E i).card = m)
    (hc : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ c)
    (hR : R.card ≤ m) (hi : i ∈ I) : (pathLast I E R i).card ≤ m^2*c := by
  unfold pathLast
  rw [pow_two, Nat.mul_assoc]
  refine le_trans (card_biUnion_le_card_mul _ _ (m*c) ?_) (Nat.mul_le_mul_right _ hR)
  intro x _
  rw [← hm i hi]
  apply card_biUnion_le_card_mul
  intro z _
  split
  · exact hc x z (by assumption)
  · simp

private theorem pathNext_in (hi : i ∈ pathNext I E R) : i ∈ I := by
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hx).1

private theorem pathGrow_end {a : ι × Finset ι} (ha : a ∈ pathGrow I E R t) : a.1 ∈ I := by
  cases t with
  | zero =>
    rw [pathGrow] at ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact pathNext_in hi
  | succ t =>
    rw [pathGrow] at ha
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact pathNext_in hi

private theorem pathGrow_card (hm : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hR : R.card ≤ m) (t : ℕ) : (pathGrow I E R t).card ≤ (m*d)^(t+1) := by
  induction t with
  | zero =>
    rw [pathGrow, pow_one]
    exact card_image_le.trans (pathNext_card hd hR)
  | succ t ih =>
    rw [pathGrow, pow_succ]
    refine le_trans (card_biUnion_le_card_mul _ _ (m*d) ?_) (Nat.mul_le_mul_right _ ih)
    exact fun _ ha => card_image_le.trans (pathNext_card hd (hm _ (pathGrow_end ha)).le)

theorem pathFamily_card (hm : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hc : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ c)
    (hR : R.card ≤ m) (s : ℕ) : (pathFamily I E R m s).card ≤ (m*d)^(s-1) * (m^2*c) := by
  by_cases hs : 2 ≤ s
  · unfold pathFamily
    have hg := pathGrow_card hm hd hR (s-2)
    rw [show s-2+1 = s-1 by omega] at hg
    refine le_trans (card_filter_le _ _) (le_trans (card_biUnion_le_card_mul _ _ (m^2*c) ?_)
      (Nat.mul_le_mul_right _ hg))
    exact fun _ ha => card_image_le.trans (pathLast_card hm hc hR (pathGrow_end ha))
  · simp [pathFamily,hs]

private theorem mem_pathGrow (f : ℕ → ι) (t : ℕ) (hf : ∀ j, j ≤ t → f j ∈ I)
    (hs : (E (f 0) ∩ R).Nonempty)
    (ha : ∀ j, j < t → (E (f j) ∩ E (f (j+1))).Nonempty) :
    (f t, (range (t+1)).image f) ∈ pathGrow I E R t := by
  induction t with
  | zero =>
    obtain ⟨x,hx⟩ := hs
    obtain ⟨hE,hR⟩ := mem_inter.mp hx
    rw [pathGrow]
    exact mem_image.mpr ⟨f 0, mem_biUnion.mpr ⟨x,hR,mem_filter.mpr ⟨hf 0 le_rfl,hE⟩⟩,
      by simp [range_add_one]⟩
  | succ t ih =>
    rw [pathGrow]
    refine mem_biUnion.mpr ⟨_, ih (fun j hj => hf j (by omega)) (fun j hj => ha j (by omega)),
      mem_image.mpr ⟨f (t+1), ?_, ?_⟩⟩
    · obtain ⟨x, hx⟩ := ha t (by omega)
      obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
      exact mem_biUnion.mpr ⟨x, hx₁, mem_filter.mpr ⟨hf _ le_rfl, hx₂⟩⟩
    · rw [range_add_one (n := t+1), image_insert]

theorem mem_pathFamily (f : ℕ → ι) (hn : 1 ≤ n) (hf : ∀ j, j ≤ n → f j ∈ I)
    (hs : (E (f 0) ∩ R).Nonempty)
    (ha : ∀ j, j < n → (E (f j) ∩ E (f (j+1))).Nonempty)
    (hlast : ∃ x ∈ R, ∃ z ∈ E (f (n-1)), x ≠ z ∧ x ∈ E (f n) ∧ z ∈ E (f n))
    (hcard : ((range (n+1)).image f).card = n+1)
    (hlo : (n+1)*(m-2) ≤ (((range (n+1)).image f).biUnion E \ R).card)
    (hhi : (((range (n+1)).image f).biUnion E \ R).card ≤ (n+1)*m) :
    (range (n+1)).image f ∈ pathFamily I E R m (n+1) := by
  refine mem_filter.mpr ⟨?_,by omega,?_,hcard,hlo,hhi⟩
  · have hg := mem_pathGrow (I := I) (E := E) f (n-1)
      (fun j hj => hf j (by omega)) hs (fun j hj => ha j (by omega))
    rw [Nat.sub_add_cancel hn] at hg
    rw [show n+1-2 = n-1 by omega]
    refine mem_biUnion.mpr ⟨_, hg, mem_image.mpr ⟨f n, ?_, ?_⟩⟩
    · obtain ⟨x,hx,z,hz,hne,hx',hz'⟩ := hlast
      refine mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨z,hz,?_⟩⟩
      rw [if_pos hne]
      exact mem_filter.mpr ⟨hf n le_rfl,hx',hz'⟩
    · rw [range_add_one (n := n), image_insert]
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hf j (Nat.le_of_lt_succ (mem_range.mp hj))

end Erdos77Bounds

#print axioms Erdos77Bounds.pathFamily_card
