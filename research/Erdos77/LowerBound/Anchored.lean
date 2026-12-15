import TraceCover
import LinearTrace

/-!
# Anchoring a trace at the deleted variable

Every trace newly possible upon restoring one variable must use that
variable. This holds for every linear realization of the trace. The key
observation is that a large linear tree always contains a large node
whose children are small, even if the original choice of child sizes
is forgotten.
-/

namespace Erdos77Bounds

open Finset

variable {V ι : Type*} [DecidableEq V] {I J : Finset ι} {E : ι → Finset V}
  {c : V → Bool} {w : V → ℝ} {p : ℝ} {i : ι} {b : Bool} {P S T : Finset V}
  {s h D H m : ℕ} {v : V}

/-- Every variable in the support lies in an allowed hyperedge. -/
theorem LinearTrace.support_subset (ht : LinearTrace I E c w p i b s P)
    (hall : ∀ j ∈ I, E j ⊆ S) : P ⊆ S := by
  induction ht with
  | node i b sizes roots sets hi hd pick children touch apart ih =>
    exact union_subset (hall i hi) (biUnion_subset_iff_forall_subset.mpr ih)

/-- Only the hyperedges contained in the support have to be retained. -/
theorem LinearTrace.reindex (ht : LinearTrace I E c w p i b s P)
    (keep : ∀ j ∈ I, E j ⊆ P → j ∈ J) : LinearTrace J E c w p i b s P := by
  induction ht with
  | node i b sizes roots sets hi hd pick children touch apart ih =>
    have hsub (x : V) (hx : x ∈ oppLabels E c i b) :
        sets x ⊆ E i ∪ (oppLabels E c i b).biUnion sets := by
      intro z hz
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨x, hx, hz⟩))
    refine .node i b sizes roots sets (keep i hi subset_union_left) hd ?_ ?_ touch apart
    · intro x hx
      have hp := pick x hx
      have hxJ := keep _ hp.valid ((children x hx).root.2.2.trans (hsub x hx))
      exact ⟨hxJ, hp.mem, hp.free, hp.least⟩
    · intro x hx
      exact ih x hx fun j hj hjP => keep j hj (hjP.trans (hsub x hx))

theorem LinearTrace.restrict
    (ht : LinearTrace (allowedCliques I E S) E c w p i b s P) (hP : P ⊆ T) :
    LinearTrace (allowedCliques I E T) E c w p i b s P :=
  ht.reindex fun _ hj hjP => mem_filter.mpr ⟨(mem_filter.mp hj).1, hjP.trans hP⟩

/-- An attached linear tree certifies the selected variable's flip. -/
theorem LinearTrace.canFlip (ht : LinearTrace I E c w p i b s P)
    (hp : Selected I E c w p i v) (hc : c v = b) : CanFlip I E c w p v s := by
  induction ht generalizing v with
  | node i b sizes roots sets hi hd pick children touch apart ih =>
    subst b
    exact .step i (c v) v sizes hi hp.mem rfl hp.free hp.least
      (fun x hx => ih x hx (pick x hx) rfl)

theorem LinearTrace.short_of_no_large (ht : LinearTrace I E c w p i b s P)
    (hl : ¬ LargeTrace I E c w p h) : s < h := by
  induction ht with
  | node i b sizes roots sets hi hd pick children touch apart ih =>
    exact lt_of_not_ge fun hge => hl ⟨i, hi, b, sizes, fun x hx =>
      ⟨ih x hx, (children x hx).canFlip (pick x hx) rfl⟩, hge⟩

theorem LinearTrace.nonterminal (ht : LinearTrace I E c w p i b s P)
    (hl : ¬ LargeTrace I E c w p h) (hn : ¬ TerminalTrace I E c w p h) :
    ¬ ∀ x ∈ E i, c x = b → p < w x := by
  cases ht with
  | node i b sizes roots sets hi hd pick children touch apart =>
    exact fun hterm => hn ⟨i, hi, b, fun x hx =>
      ⟨_, (children x hx).short_of_no_large hl, (children x hx).canFlip (pick x hx) rfl⟩,
      hterm⟩

variable [Fintype V] {y : Draw V} {aux : Finset V → Draw V → Prop}

/-- If erasing v restores survival, every linear obstruction contains v. -/
theorem LinearTrace.anchored
    (ht : LinearTrace (allowedCliques I E S) E y.1 (drawWeight y) 1 i b s P)
    (hs : survives I E h aux (S.erase v) y)
    (hcase : h ≤ s ∨ ∀ x ∈ E i, y.1 x = b → 1 < drawWeight y x) :
    P ⊆ S ∧ v ∈ P := by
  have hP : P ⊆ S := ht.support_subset fun _ hj => (mem_filter.mp hj).2
  refine ⟨hP, ?_⟩
  by_contra hv
  have hsub : P ⊆ S.erase v := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => hv (e ▸ hx), hP hx⟩
  have ht' := ht.restrict hsub
  rcases hcase with hge | hterm
  · exact (ht'.short_of_no_large hs.2.2).not_ge hge
  · exact ht'.nonterminal hs.2.2 hs.2.1 hterm

/-- A charged trace has a linear witness rooted at i, anchored at v, of
the exact support size required for the counting estimate. -/
theorem traceAt.anchored (ht : traceAt I E h S y s)
    (hs : survives I E h aux (S.erase v) y)
    (hm : 1 ≤ m) (he : ∀ j ∈ I, (E j).card = m) (hD : D ≤ m)
    (hl : ¬ HeavyDanger (allowedCliques I E S) E y.1 (drawWeight y) 1 D)
    (hsp : TraceSparse (DangerFamily (allowedCliques I E S) E y.1 (drawWeight y) 1) H)
    (hsize : s ≤ H) :
    ∃ i b P, LinearTrace (allowedCliques I E S) E y.1 (drawWeight y) 1 i b s P ∧
      P ⊆ S ∧ v ∈ P ∧ P.card = 1 + s * (m-1) ∧
      (s < h → ∀ x ∈ E i, y.1 x = b → 1 < drawWeight y x) := by
  obtain ⟨i, hi, b, sizes, hc, rfl, hcase⟩ := ht
  have hm' (j : ι) (hj : j ∈ allowedCliques I E S) : (E j).card = m :=
    he j (mem_filter.mp hj).1
  have hnf := nonfree_of_no_heavy hl (fun j hj => hD.trans_eq (hm' j hj).symm)
  obtain ⟨P, hw⟩ := linear_of_children hsp hnf hi hsize (fun x hx => (hc x hx).2)
  obtain ⟨hsub, hv⟩ := hw.anchored hs hcase
  exact ⟨i, b, P, hw, hsub, hv, hw.card hm hm', fun hlt => hcase.resolve_left hlt.not_ge⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.LinearTrace.restrict
#print axioms Erdos77Bounds.traceAt.anchored
