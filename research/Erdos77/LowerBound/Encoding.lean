import LinearTrace
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Labelling the nodes of a linear trace

The node set of a grafted trace is a fresh root together with a disjoint
union of the child node sets. The depth increases by one in every child.
Transport along any bijection allows arbitrary labellings by Fin s.
-/

namespace Erdos77Bounds
open Finset

variable {V ι : Type*} [DecidableEq V]

/-- The labelled realization of a witness, including all colour and
minimum-weight constraints. The root here does not have a parent edge. -/
structure EncodedTrace (α : Type*) (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (i : ι) (b : Bool) (P : Finset V) where
  root : α
  φ : α → ι
  par : α → α
  col : α → Bool
  depth : α → ℕ
  rootIdx : φ root = i
  rootCol : col root = b
  rootPar : par root = root
  decrease : ∀ a, a ≠ root → depth (par a) < depth a
  assigned : ∀ a, φ a ∈ I
  cover : ∀ x, x ∈ P ↔ ∃ a, x ∈ E (φ a)
  attach : ∀ a, a ≠ root → ∃ x,
    E (φ a) ∩ E (φ (par a)) = {x} ∧
    Selected I E c w p (φ a) x ∧ c x = col a ∧ c x ≠ col (par a)
  children : ∀ a, ∀ x ∈ E (φ a), c x ≠ col a →
    ∃ j, j ≠ root ∧ par j = a ∧ x ∈ E (φ j)
  disjoint : ∀ a j, a ≠ j → par a ≠ j → par j ≠ a → Disjoint (E (φ a)) (E (φ j))

variable {α β : Type*} {I : Finset ι} {E : ι → Finset V} {c : V → Bool}
  {w : V → ℝ} {p : ℝ} {i : ι} {b : Bool} {P : Finset V} {s : ℕ}

namespace EncodedTrace

variable (T : EncodedTrace α I E c w p i b P)

def relabel (e : α ≃ β) : EncodedTrace β I E c w p i b P where
  root := e T.root
  φ := fun a => T.φ (e.symm a)
  par := fun a => e (T.par (e.symm a))
  col := fun a => T.col (e.symm a)
  depth := fun a => T.depth (e.symm a)
  rootIdx := by simp [T.rootIdx]
  rootCol := by simp [T.rootCol]
  rootPar := by simp [T.rootPar]
  decrease := by
    intro a ha
    simpa only [e.symm_apply_apply] using T.decrease (e.symm a)
      (fun h => ha ((e.apply_symm_apply a).symm.trans (congrArg e h)))
  assigned := fun a => T.assigned (e.symm a)
  cover := by
    intro x
    rw [T.cover]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨e a, by simpa⟩
    · rintro ⟨a, ha⟩
      exact ⟨e.symm a, ha⟩
  attach := by
    intro a ha
    simpa only [e.symm_apply_apply] using T.attach (e.symm a)
      (fun h => ha ((e.apply_symm_apply a).symm.trans (congrArg e h)))
  children := by
    intro a x hx hc
    obtain ⟨j, hj, hp, hxj⟩ := T.children _ x hx hc
    exact ⟨e j, e.injective.ne hj, by simp [hp], by simpa⟩
  disjoint := by
    intro a j hne hpar hpar'
    exact T.disjoint _ _ (e.symm.injective.ne hne)
      (fun he => hpar ((congrArg e he).trans (e.apply_symm_apply j)))
      (fun he => hpar' ((congrArg e he).trans (e.apply_symm_apply a)))

theorem connected (B : Finset α) (hb : B.Nonempty) (hr : T.root ∉ B) :
    ∃ a ∈ B, T.par a ∉ B := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image B T.depth hb
  have hne : a ≠ T.root := fun h => hr (h ▸ ha)
  exact ⟨a, ha, fun hp => (T.decrease a hne).not_ge (hmin _ hp)⟩

theorem subset (a : α) : E (T.φ a) ⊆ P :=
  fun x hx => (T.cover x).mpr ⟨a,hx⟩

/-- A variable of the initial root colour in the root hyperedge occurs
nowhere else in the trace. -/
theorem root_private {x : V} (hx : x ∈ E i) (hc : c x = b) (a : α)
    (ha : x ∈ E (T.φ a)) : a = T.root := by
  have hx' : x ∈ E (T.φ T.root) := T.rootIdx.symm ▸ hx
  by_contra hne
  by_cases hp : T.par a = T.root
  · obtain ⟨z, htouch, _, _, hz⟩ := T.attach a hne
    rw [hp] at htouch hz
    have he := (eq_singleton_iff_unique_mem.mp htouch).2 x (mem_inter.mpr ⟨ha,hx'⟩)
    exact hz (he ▸ hc.trans T.rootCol.symm)
  exact disjoint_left.mp (T.disjoint a T.root hne hp
    (by rw [T.rootPar]; exact Ne.symm hne)) ha hx'

theorem injective (hm : ∀ j ∈ I, 2 ≤ (E j).card) : Function.Injective T.φ := by
  have noeq (a : α) (ha : a ≠ T.root) : T.φ a ≠ T.φ (T.par a) := by
    intro he
    obtain ⟨z,hz,_⟩ := T.attach a ha
    rw [← he, inter_self] at hz
    have h := hm _ (T.assigned a)
    rw [hz, card_singleton] at h
    omega
  intro a j he
  by_contra hne
  have hp (x y : α) (hxy : x ≠ y) (heq : T.φ x = T.φ y) : T.par x ≠ y := by
    rintro rfl
    exact noeq x (fun h => hxy (by rw [h, T.rootPar])) heq
  have hd := T.disjoint a j hne (hp a j hne he) (hp j a (Ne.symm hne) he.symm)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hm _ (T.assigned a)))
  exact disjoint_left.mp hd hx (he ▸ hx)

end EncodedTrace

private theorem graft_encoded (sizes : V → ℕ) (roots : V → ι) (sets : V → Finset V)
    (hi : i ∈ I) (pick : ∀ x ∈ oppLabels E c i b, Selected I E c w p (roots x) x)
    (touch : ∀ x ∈ oppLabels E c i b, E i ∩ sets x = {x})
    (apart : (↑(oppLabels E c i b) : Set V).PairwiseDisjoint sets)
    (ih : ∀ x ∈ oppLabels E c i b,
      Nonempty (EncodedTrace (Fin (sizes x)) I E c w p (roots x) (c x) (sets x))) :
    Nonempty (EncodedTrace (Fin (1 + ∑ x ∈ oppLabels E c i b, sizes x)) I E c w p i b
      (E i ∪ (oppLabels E c i b).biUnion sets)) := by
  classical
  let Y := oppLabels E c i b
  let N := Unit ⊕ ((y : ↥Y) × Fin (sizes y.val))
  let T (y : ↥Y) := Classical.choice (ih y.val y.property)
  let r : N := Sum.inl ()
  let node (y : ↥Y) (k : Fin (sizes y.val)) : N := Sum.inr ⟨y,k⟩
  let φ : N → ι := Sum.elim (fun _ => i) (fun a => (T a.1).φ a.2)
  let par : N → N := Sum.elim (fun _ => r) (fun a =>
    if a.2 = (T a.1).root then r else node a.1 ((T a.1).par a.2))
  let col : N → Bool := Sum.elim (fun _ => b) (fun a => (T a.1).col a.2)
  let depth : N → ℕ := Sum.elim (fun _ => 0) (fun a => (T a.1).depth a.2 + 1)
  have hroot (y : ↥Y) : par (node y (T y).root) = r := if_pos rfl
  have hpar (y : ↥Y) (k : Fin (sizes y.val)) (h : k ≠ (T y).root) :
      par (node y k) = node y ((T y).par k) := if_neg h
  have hnode (y : ↥Y) (k : Fin (sizes y.val)) : node y k ≠ r := by
    simp [node, r]
  have hrootDisjoint (y : ↥Y) (k : Fin (sizes y.val)) (hp : par (node y k) ≠ r) :
      Disjoint (E i) (E ((T y).φ k)) := by
    apply disjoint_left.mpr
    intro x hxi hxk
    have he := (eq_singleton_iff_unique_mem.mp (touch y.val y.property)).2 x
      (mem_inter.mpr ⟨hxi, (T y).subset k hxk⟩)
    have hk := (T y).root_private (pick y.val y.property).mem rfl k (he ▸ hxk)
    exact hp (hk ▸ hroot y)
  have hCard : Fintype.card N = Fintype.card (Fin (1 + ∑ x ∈ Y, sizes x)) := by
    simp only [N, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_fin]
    rw [← Finset.sum_attach Y sizes]
    simp only [attach_eq_univ]
  let e := Fintype.equivOfCardEq hCard
  suffices Nonempty (EncodedTrace N I E c w p i b (E i ∪ Y.biUnion sets)) by
    exact ⟨(Classical.choice this).relabel e⟩
  refine ⟨⟨r, φ, par, col, depth, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (⟨⟩ | ⟨y,k⟩) ha
    · exact (ha rfl).elim
    change depth (par (node y k)) < (T y).depth k + 1
    by_cases hk : k = (T y).root
    · rw [hk, hroot]
      exact Nat.succ_pos _
    rw [hpar y k hk]
    exact Nat.succ_lt_succ ((T y).decrease k hk)
  · rintro (⟨⟩ | ⟨y,k⟩)
    · exact hi
    exact (T y).assigned k
  · intro x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact ⟨r,hx⟩
      obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
      obtain ⟨k,hk⟩ := ((T ⟨y,hy⟩).cover x).mp hxy
      exact ⟨node ⟨y,hy⟩ k,hk⟩
    · rintro ⟨⟨⟨⟩⟩ | ⟨y,k⟩, hx⟩
      · exact mem_union.mpr (.inl hx)
      exact mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨y.val,y.property,(T y).subset k hx⟩))
  · rintro (⟨⟩ | ⟨y,k⟩) ha
    · exact (ha rfl).elim
    change ∃ x, E ((T y).φ k) ∩ E (φ (par (node y k))) = {x} ∧
      Selected I E c w p ((T y).φ k) x ∧ c x = (T y).col k ∧ c x ≠ col (par (node y k))
    by_cases hk : k = (T y).root
    · rw [hk, hroot, (T y).rootIdx, (T y).rootCol]
      obtain ⟨hyE,hyc⟩ := mem_filter.mp y.property
      refine ⟨y.val, ?_, pick y.val y.property, rfl, hyc⟩
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_inter.mpr ⟨(pick y.val y.property).mem,hyE⟩, fun x hx => ?_⟩
      obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
      have hx' : x ∈ E ((T y).φ (T y).root) := by rw [(T y).rootIdx]; exact hx1
      exact (eq_singleton_iff_unique_mem.mp (touch y.val y.property)).2 x
        (mem_inter.mpr ⟨hx2,(T y).subset _ hx'⟩)
    rw [hpar y k hk]
    exact (T y).attach k hk
  · rintro (⟨⟩ | ⟨y,k⟩) x hx hc
    · let z : ↥Y := ⟨x, mem_filter.mpr ⟨hx,hc⟩⟩
      refine ⟨node z (T z).root, hnode _ _, hroot _, ?_⟩
      change x ∈ E ((T z).φ (T z).root)
      rw [(T z).rootIdx]
      exact (pick z.val z.property).mem
    obtain ⟨j,hj,hp,hxj⟩ := (T y).children k x hx hc
    exact ⟨node y j, hnode _ _, (hpar y j hj).trans (congrArg (node y) hp), hxj⟩
  · rintro (⟨⟩ | ⟨y,k⟩) (⟨⟩ | ⟨z,l⟩) hne hp hq
    · exact (hne rfl).elim
    · exact hrootDisjoint z l hq
    · exact (hrootDisjoint y k hp).symm
    by_cases he : y = z
    · subst z
      apply (T y).disjoint k l
      · exact fun h => hne (congrArg (node y) h)
      · intro h
        by_cases hk : k = (T y).root
        · rw [hk, (T y).rootPar] at h
          exact hne (congrArg (node y) (hk.trans h))
        exact hp ((hpar y k hk).trans (congrArg (node y) h))
      · intro h
        by_cases hl : l = (T y).root
        · rw [hl, (T y).rootPar] at h
          exact hne (congrArg (node y) (hl.trans h).symm)
        exact hq ((hpar y l hl).trans (congrArg (node y) h))
    exact Disjoint.mono ((T y).subset k) ((T z).subset l)
      (apart y.property z.property (fun h => he (Subtype.ext h)))

/-- Number the actual nodes of a linear trace from zero to s−1. -/
theorem LinearTrace.encode (ht : LinearTrace I E c w p i b s P) :
    Nonempty (EncodedTrace (Fin s) I E c w p i b P) := by
  induction ht with
  | node i b sizes roots sets hi hd pick children touch apart ih =>
    exact graft_encoded sizes roots sets hi pick touch apart ih

end Erdos77Bounds

#print axioms Erdos77Bounds.LinearTrace.encode
#print axioms Erdos77Bounds.EncodedTrace.connected
#print axioms Erdos77Bounds.EncodedTrace.injective
