import Encoding
import Canonical
import Embed

/-!
# Disjoint blocks of a labelled trace

Each attaching variable belongs to its child's block and is removed
from its parent's block. The blocks depend only on the parent map and
the assigned hyperedges. They partition the support, each is initially
monochromatic and its colour follows from the root colour.
-/

namespace Erdos77Bounds
open Finset

variable {α V ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq V]

def nodeChildren (r : α) (par : α → α) (a : α) : Finset α :=
  univ.filter fun j => j ≠ r ∧ par j = a

def childLabels (E : ι → Finset V) (r : α) (par : α → α) (φ : α → ι) (a : α) : Finset V :=
  (nodeChildren r par a).biUnion fun j => E (φ j) ∩ E (φ a)

def nodeBlock (E : ι → Finset V) (r : α) (par : α → α) (φ : α → ι) (a : α) : Finset V :=
  E (φ a) \ childLabels E r par φ a

theorem mem_nodeChildren {r j a : α} {par : α → α} :
    j ∈ nodeChildren r par a ↔ j ≠ r ∧ par j = a := by
  simp [nodeChildren]

theorem nodeChildren_card_sum (r : α) (par : α → α) :
    ∑ a, (nodeChildren r par a).card = Fintype.card α - 1 := by
  have h := card_eq_sum_card_fiberwise (f := par) (s := univ.erase r) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_erase_of_mem (mem_univ _), card_univ] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro a _
  congr 1
  ext j
  simp [nodeChildren]

theorem parentLeaves_iff {r a : α} {par : α → α} :
    a ∈ parentLeaves r par ↔ nodeChildren r par a = ∅ := by
  simp [parentLeaves, nodeChildren, filter_eq_empty_iff]

namespace EncodedTrace

variable {I : Finset ι} {E : ι → Finset V} {c : V → Bool} {w : V → ℝ}
  {p : ℝ} {i : ι} {b : Bool} {P : Finset V} {a j : α} {x : V}
  (T : EncodedTrace α I E c w p i b P)

omit [Fintype α] [DecidableEq α] in
theorem adjacent (a : α) (ha : a ≠ T.root) :
    (E (T.φ a) ∩ E (T.φ (T.par a))).Nonempty := by
  obtain ⟨x,h,_⟩ := T.attach a ha
  exact ⟨x,(eq_singleton_iff_unique_mem.mp h).1⟩

omit [Fintype α] [DecidableEq α] in
theorem incoming (ha : a ≠ T.root) (hx : x ∈ E (T.φ a) ∩ E (T.φ (T.par a))) :
    Selected I E c w p (T.φ a) x ∧ c x = T.col a ∧ c x ≠ T.col (T.par a) := by
  obtain ⟨z, hz, h⟩ := T.attach a ha
  obtain rfl := (eq_singleton_iff_unique_mem.mp hz).2 x hx
  exact h

omit [Fintype α] [DecidableEq α] in
theorem alternate (a : α) (ha : a ≠ T.root) : T.col a ≠ T.col (T.par a) := by
  obtain ⟨_, _, _, he, hn⟩ := T.attach a ha
  exact fun h => hn (he.trans h)

omit [DecidableEq α] in
theorem colour_unique (f : α → Bool) (hr : f T.root = b)
    (ha : ∀ a, a ≠ T.root → f a ≠ f (T.par a)) : f = T.col := by
  let B := univ.filter fun x => f x ≠ T.col x
  have hroot : T.root ∉ B := by simp [B, hr, T.rootCol]
  funext x
  by_contra hx
  obtain ⟨a, h, hp⟩ := T.connected B ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩ hroot
  have hn : a ≠ T.root := fun e => hroot (e ▸ h)
  have he : f (T.par a) = T.col (T.par a) := by simpa [B] using hp
  have h1 := ha a hn
  have h2 := T.alternate a hn
  rw [he] at h1
  apply (mem_filter.mp h).2
  cases hfa : f a <;> cases hca : T.col a <;> cases hpa : T.col (T.par a) <;>
    simp_all

theorem mem_childLabels :
    x ∈ childLabels E T.root T.par T.φ a ↔ x ∈ E (T.φ a) ∧ c x ≠ T.col a := by
  constructor
  · intro hx
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp hx
    obtain ⟨hn,rfl⟩ := mem_nodeChildren.mp hj
    exact ⟨(mem_inter.mp h).2,(T.incoming hn h).2.2⟩
  · rintro ⟨hx, hc⟩
    obtain ⟨j, hn, hp, hj⟩ := T.children a x hx hc
    exact mem_biUnion.mpr ⟨j, mem_nodeChildren.mpr ⟨hn,hp⟩, mem_inter.mpr ⟨hj,hx⟩⟩

theorem mem_block :
    x ∈ nodeBlock E T.root T.par T.φ a ↔ x ∈ E (T.φ a) ∧ c x = T.col a := by
  rw [nodeBlock, mem_sdiff, T.mem_childLabels]
  constructor
  · exact fun ⟨hx,hn⟩ => ⟨hx, by_contra fun h => hn ⟨hx,h⟩⟩
  · exact fun ⟨hx,hc⟩ => ⟨hx,fun h => h.2 hc⟩

theorem blocks_disjoint (hne : a ≠ j) :
    Disjoint (nodeBlock E T.root T.par T.φ a) (nodeBlock E T.root T.par T.φ j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨ha,hca⟩ := T.mem_block.mp hx
  obtain ⟨hj,hcj⟩ := T.mem_block.mp hy
  by_cases hp : T.par a = j
  · have hn : a ≠ T.root := fun h => hne (by rw [← hp,h,T.rootPar])
    exact T.alternate a hn (hca.symm.trans (hp.symm ▸ hcj))
  by_cases hq : T.par j = a
  · have hn : j ≠ T.root := fun h => hne (by rw [← hq,h,T.rootPar])
    exact T.alternate j hn (hcj.symm.trans (hq.symm ▸ hca))
  exact disjoint_left.mp (T.disjoint a j hne hp hq) ha hj

theorem blocks_cover : univ.biUnion (nodeBlock E T.root T.par T.φ) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact T.subset a (T.mem_block.mp ha).1
  · intro hx
    obtain ⟨a,ha⟩ := (T.cover x).mp hx
    by_cases hc : c x = T.col a
    · exact mem_biUnion.mpr ⟨a,mem_univ _,T.mem_block.mpr ⟨ha,hc⟩⟩
    obtain ⟨j,hn,rfl,hj⟩ := T.children a x ha hc
    exact mem_biUnion.mpr ⟨j,mem_univ _,
      T.mem_block.mpr ⟨hj,(T.incoming hn (mem_inter.mpr ⟨hj,ha⟩)).2.1⟩⟩

theorem childLabels_card (a : α) :
    (childLabels E T.root T.par T.φ a).card = (nodeChildren T.root T.par a).card := by
  have hd : (↑(nodeChildren T.root T.par a) : Set α).PairwiseDisjoint
      (fun j => E (T.φ j) ∩ E (T.φ a)) := by
    intro j hj k hk hne
    obtain ⟨hjr,hjp⟩ := mem_nodeChildren.mp hj
    obtain ⟨hkr,hkp⟩ := mem_nodeChildren.mp hk
    apply disjoint_left.mpr
    intro x hx hy
    have hcx := (T.incoming hjr (x := x) (by rw [hjp]; exact hx)).2.1
    have hcy := (T.incoming hkr (x := x) (by rw [hkp]; exact hy)).2.1
    exact disjoint_left.mp (T.blocks_disjoint hne)
      (T.mem_block.mpr ⟨(mem_inter.mp hx).1,hcx⟩) (T.mem_block.mpr ⟨(mem_inter.mp hy).1,hcy⟩)
  unfold childLabels
  rw [card_biUnion hd]
  calc
    _ = ∑ _ ∈ nodeChildren T.root T.par a, (1 : ℕ) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hn,hp⟩ := mem_nodeChildren.mp hj
      obtain ⟨x,hx,_⟩ := T.attach j hn
      rw [← hp, hx, card_singleton]
    _ = _ := by simp

theorem childLabels_card_sum :
    ∑ a, (childLabels E T.root T.par T.φ a).card = Fintype.card α - 1 := by
  simp only [T.childLabels_card, nodeChildren_card_sum]

theorem block_card (a : α) :
    (nodeBlock E T.root T.par T.φ a).card + (nodeChildren T.root T.par a).card =
      (E (T.φ a)).card := by
  rw [← T.childLabels_card]
  exact card_sdiff_add_card_eq_card fun _ hx => (T.mem_childLabels.mp hx).1

theorem block_min (ha : a ≠ T.root) (hx : x ∈ E (T.φ a) ∩ E (T.φ (T.par a))) :
    x ∈ nodeBlock E T.root T.par T.φ a ∧ w x ≤ p ∧
      ∀ z ∈ nodeBlock E T.root T.par T.φ a, w x ≤ w z := by
  obtain ⟨hs,hc,_⟩ := T.incoming ha hx
  refine ⟨T.mem_block.mpr ⟨hs.mem,hc⟩, hs.free, fun z hz => ?_⟩
  obtain ⟨hz,hzc⟩ := T.mem_block.mp hz
  exact hs.least z hz (hzc.trans hc.symm)

theorem terminal (ht : ∀ z ∈ E i, c z = b → p < w z) :
    ∀ z ∈ nodeBlock E T.root T.par T.φ T.root, p < w z := by
  intro z hz
  obtain ⟨hz,hc⟩ := T.mem_block.mp hz
  rw [T.rootIdx] at hz
  exact ht z hz (hc.trans T.rootCol)

theorem leaf_block (ha : a ∈ parentLeaves T.root T.par) :
    nodeBlock E T.root T.par T.φ a = E (T.φ a) := by
  simp [nodeBlock, childLabels, parentLeaves_iff.mp ha]

theorem leaf_choice (ha : a ∈ parentLeaves T.root T.par) (hn : a ≠ T.root)
    (hx : x ∈ E (T.φ a) ∩ E (T.φ (T.par a))) : LeafChoice I E c w p (T.φ a) x := by
  obtain ⟨hs,hc,_⟩ := T.incoming hn hx
  have hmono (z : V) (hz : z ∈ E (T.φ a)) : c z = c x :=
    (T.mem_block.mp ((T.leaf_block ha).symm ▸ hz)).2.trans hc.symm
  exact ⟨hs.valid,hs.mem,hs.free,hmono,fun z hz => hs.least z hz (hmono z hz)⟩

end EncodedTrace
end Erdos77Bounds

#print axioms Erdos77Bounds.EncodedTrace.blocks_cover
#print axioms Erdos77Bounds.EncodedTrace.childLabels_card_sum
#print axioms Erdos77Bounds.EncodedTrace.leaf_choice
