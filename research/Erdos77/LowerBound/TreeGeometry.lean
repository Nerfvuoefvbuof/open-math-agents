import GridStrict
import PlacementBound

/-!
# Geometry shared by all realizations of a fixed placement
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] {s : ℕ}

def freeLeaves (f : Pointing (s+1)) := (parentLeaves f.1 (decodeParent f)).erase f.2.1

def placedBlock (E : ι → Finset V) (f : Pointing (s+1)) (φ : Fin (s+1) → ι) :=
  nodeBlock E f.1 (decodeParent f) φ

def placedSupport (E : ι → Finset V) (φ : Fin (s+1) → ι) :=
  univ.biUnion (fun x => E (φ x))

structure Geometry (E : ι → Finset V) (f : Pointing (s+1)) (φ : Fin (s+1) → ι)
    (m : ℕ) (u : Fin (s+1) → V) (c : Fin (s+1) → Bool) : Prop where
  alt : ∀ x, x ≠ f.1 → c x ≠ c (decodeParent f x)
  link : ∀ x, x ≠ f.1 → u x ∈ E (φ x) ∩ E (φ (decodeParent f x))
  nonroot : ∀ x ∈ freeLeaves f, x ≠ f.1
  blocks : ∀ x, x ≠ f.1 → u x ∈ placedBlock E f φ x
  size : ∀ x, (placedBlock E f φ x).card + (nodeChildren f.1 (decodeParent f) x).card = m
  disj : ∀ x y, x ≠ y → Disjoint (placedBlock E f φ x) (placedBlock E f φ y)

variable {I : Finset ι} {E : ι → Finset V} {S : Finset V} {v : V} {M h D H m : ℕ}
  {f : Pointing (s+1)} {φ : Fin (s+1) → ι} {u : Fin (s+1) → V} {c : Fin (s+1) → Bool}

theorem support_member (x : Fin (s+1)) : E (φ x) ⊆ placedSupport E φ :=
  fun _ hx => mem_biUnion.mpr ⟨x,mem_univ _,hx⟩

theorem Geometry.leaf_mem (G : Geometry E f φ m u c) (x) (hx : x ∈ freeLeaves f) :
    u x ∈ placedSupport E φ :=
  support_member x (mem_inter.mp (G.link x (G.nonroot x hx))).1

theorem Geometry.leaf_inj (G : Geometry E f φ m u c) : Set.InjOn u (freeLeaves f) := by
  intro a ha b hb he
  by_contra hn
  exact disjoint_left.mp (G.disj a b hn) (G.blocks a (G.nonroot a ha))
    (he.symm ▸ G.blocks b (G.nonroot b hb))

theorem EncodedTrace.placed_eq {A : Finset ι} {col : V → Bool} {w : V → ℝ}
    {i : ι} {b : Bool} {P : Finset V} {p : ℝ}
    (T : EncodedTrace (Fin (s+1)) A E col w p i b P) (he : T.φ = φ) :
    P = placedSupport E φ := by
  ext x
  rw [T.cover,he]
  simp [placedSupport]

theorem geometry_of_grid {y : Grid V M} (hy : gridPresented I E h D H S v f φ y)
    (he : ∀ i ∈ I, (E i).card = m)
    (label : ι → ι → V)
    (hlab : ∀ i ∈ I, ∀ j ∈ I, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j) :
    ∃ c, Geometry E f φ m (leafLabel label f φ) c := by
  obtain ⟨_,_,_,_,T,hφ,hr,hp,_⟩ := hy
  have hi (x) : T.φ x ∈ I := (mem_filter.mp (T.assigned x)).1
  have hl (x) (hx : x ≠ T.root) :=
    hlab _ (hi x) _ (hi (T.par x)) (T.adjacent x hx)
  refine ⟨T.col,?_⟩
  constructor
  · rw [← hr,← hp]
    exact T.alternate
  · unfold leafLabel
    rw [← hr,← hp,← hφ]
    exact hl
  · unfold freeLeaves
    rw [← hr,← hp]
    exact fun _ hx => T.unmarked_leaf_ne_root hx
  · unfold placedBlock leafLabel
    rw [← hr,← hp,← hφ]
    exact fun x hx => (T.block_min hx (hl x hx)).1
  · unfold placedBlock
    rw [← hr,← hp,← hφ]
    exact fun x => (T.block_card x).trans (he _ (hi x))
  · unfold placedBlock
    rw [← hr,← hp,← hφ]
    exact fun _ _ hn => T.blocks_disjoint hn

theorem placedSupport_size [Fintype ι] [DecidableEq ι]
    (hφ : φ ∈ placements (allowedCliques I E S) E v f)
    (he : ∀ i ∈ I, (E i).card = m) (hs : s+1 ≤ H) :
    v ∈ placedSupport E φ ∧ placedSupport E φ ⊆ S ∧ (placedSupport E φ).card ≤ H*m := by
  obtain ⟨_,h,hv,_⟩ := mem_filter.mp hφ
  refine ⟨support_member _ hv,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp (h x)).2 hx
  · unfold placedSupport
    apply le_trans card_biUnion_le
    calc
      _ = ∑ _x : Fin (s+1), m := sum_congr rfl fun x _ => he _ (mem_filter.mp (h x)).1
      _ = (s+1)*m := by simp
      _ ≤ H*m := Nat.mul_le_mul_right _ hs

end
end Erdos77Bounds
#print axioms Erdos77Bounds.geometry_of_grid
