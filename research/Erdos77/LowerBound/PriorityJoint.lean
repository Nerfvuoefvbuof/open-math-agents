import Priority
import TraceBlocks

/-!
# The simultaneous priority test on the leaves of a placement

Different leaves attach at different variables. We can therefore
apply the product formula for the priority permutation and reindex
the product by leaves, even when some candidate sets intersect.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι α : Type*} [DecidableEq V] {I J : Finset ι} {E : ι → Finset V}
  {c : V → Bool} {w : V → ℝ} {p : ℝ} {i : ι} {b : Bool} {P : Finset V}

namespace EncodedTrace

/-- Restore the discarded hyperedges without modifying the witness. -/
def enlarge (T : EncodedTrace α I E c w p i b P) (hsub : I ⊆ J) :
    EncodedTrace α J E c w p i b P where
  root := T.root
  φ := T.φ
  par := T.par
  col := T.col
  depth := T.depth
  rootIdx := T.rootIdx
  rootCol := T.rootCol
  rootPar := T.rootPar
  decrease := T.decrease
  assigned := fun a => hsub (T.assigned a)
  cover := T.cover
  attach := by
    intro a ha
    obtain ⟨x,hx,hs,hc⟩ := T.attach a ha
    exact ⟨x,hx,⟨hsub hs.valid,hs.mem,hs.free,hs.least⟩,hc⟩
  children := T.children
  disjoint := T.disjoint

variable [Fintype α] [DecidableEq α]

/-- The pointed leaf is exempt, so no remaining leaf is the root,
even in the one-node case. -/
theorem unmarked_leaf_ne_root (T : EncodedTrace α I E c w p i b P) {a t : α}
    (ha : a ∈ (parentLeaves T.root T.par).erase t) : a ≠ T.root := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  intro he
  have ht : t ∈ univ.erase T.root := mem_erase.mpr
    ⟨fun e => hne (he.trans e.symm), mem_univ _⟩
  obtain ⟨j,hj,hp⟩ := T.connected _ ⟨t,ht⟩ (notMem_erase _ _)
  have hpar : T.par j = T.root := by simpa using hp
  exact (mem_filter.mp ha).2 j (mem_erase.mp hj).1 (hpar.trans he.symm)

/-- A canonical witness forces the designated index to win in each
leaf's eligible family. The labels of these tests are distinct. -/
theorem leaf_winners {A : Finset ι} {rank : V → ι → ℕ}
    (T : EncodedTrace α (canonicalFamily A E c w p rank) E c w p i b P)
    (t : α) (label : ι → ι → V)
    (hlab : ∀ i ∈ A, ∀ j ∈ A, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j) :
    let L := (parentLeaves T.root T.par).erase t
    let u := fun a => label (T.φ a) (T.φ (T.par a))
    Set.InjOn u L ∧ ∀ a ∈ L, LeafChoice A E c w p (T.φ a) (u a) ∧
      ∀ j, LeafChoice A E c w p j (u a) → rank (u a) (T.φ a) ≤ rank (u a) j := by
  let L := (parentLeaves T.root T.par).erase t
  let u := fun a => label (T.φ a) (T.φ (T.par a))
  have hmem (a : α) (ha : a ∈ L) : u a ∈ E (T.φ a) ∩ E (T.φ (T.par a)) :=
    hlab _ (canonicalFamily_subset (T.assigned a)) _
      (canonicalFamily_subset (T.assigned _)) (T.adjacent a (T.unmarked_leaf_ne_root ha))
  have hblock (a : α) (ha : a ∈ L) : u a ∈ nodeBlock E T.root T.par T.φ a :=
    (T.block_min (T.unmarked_leaf_ne_root ha) (hmem a ha)).1
  constructor
  · intro a ha j hj he
    by_contra hne
    have he' : u a = u j := he
    exact disjoint_left.mp (T.blocks_disjoint hne) (hblock a ha) (he'.symm ▸ hblock j hj)
  · intro a ha
    have h := T.leaf_choice (mem_erase.mp ha).2 (T.unmarked_leaf_ne_root ha) (hmem a ha)
    obtain ⟨hI,hwin⟩ := mem_canonicalFamily.mp h.valid
    have h' : LeafChoice A E c w p (T.φ a) (u a) := ⟨hI,h.mem,h.free,h.mono,h.least⟩
    exact ⟨h', hwin _ h'⟩

end EncodedTrace

variable [Fintype V] [Fintype ι] [DecidableEq ι]

/-- One factor per leaf, after reindexing the priority product using
the distinct attachment labels. -/
theorem priority_joint (L : Finset α) (u : α → V) (φ : α → ι)
    (A : V → Finset ι) (Ω : Finset (Equiv.Perm (V × ι)))
    (h : ∀ π ∈ Ω, Set.InjOn u L ∧ ∀ a ∈ L, φ a ∈ A (u a) ∧
      ∀ j ∈ A (u a), leafRank π (u a) (φ a) ≤ leafRank π (u a) j) :
    (Ω.card : ℝ) / Fintype.card (Equiv.Perm (V × ι)) ≤
      ∏ a ∈ L, (1 : ℝ) / (A (u a)).card := by
  by_cases hL : L.Nonempty
  · obtain ⟨t,ht⟩ := hL
    by_cases hΩ : Ω.Nonempty
    · obtain ⟨π₀,hπ₀⟩ := hΩ
      have hinj := (h π₀ hπ₀).1
      let X := L.image u
      let r (x : V) := if hx : x ∈ X then φ (mem_image.mp hx).choose else φ t
      have he (a : α) (ha : a ∈ L) : r (u a) = φ a := by
        have hu : u a ∈ X := mem_image_of_mem u ha
        rw [show r (u a) = _ from dif_pos hu]
        obtain ⟨hh,hj⟩ := (mem_image.mp hu).choose_spec
        exact congrArg φ (hinj hh ha hj)
      have hr (x : V) (hx : x ∈ X) : r x ∈ A x := by
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        rw [he a ha]
        exact ((h π₀ hπ₀).2 a ha).1
      have hsub : Ω ⊆ priorityWins X A r := by
        intro π hπ
        refine mem_filter.mpr ⟨mem_univ _, fun x hx j hj => ?_⟩
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        rw [he a ha]
        exact ((h π hπ).2 a ha).2 j hj
      apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
        (by positivity : 0 ≤ (Fintype.card (Equiv.Perm (V × ι)) : ℝ)))
      rw [priorityWins_probability X A r hr]
      exact le_of_eq (prod_image hinj)
    rw [not_nonempty_iff_eq_empty.mp hΩ, card_empty, Nat.cast_zero, zero_div]
    exact prod_nonneg fun _ _ => by positivity
  rw [not_nonempty_iff_eq_empty.mp hL, prod_empty]
  exact (div_le_one (by exact_mod_cast Fintype.card_pos : 0 <
    (Fintype.card (Equiv.Perm (V × ι)) : ℝ))).mpr (Nat.cast_le.mpr (card_le_univ _))

end
end Erdos77Bounds

#print axioms Erdos77Bounds.EncodedTrace.leaf_winners
#print axioms Erdos77Bounds.priority_joint
