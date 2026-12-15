import Anchored

/-!
# Canonical leaf choices

Several monochromatic hyperedges may certify the same flip in one
step. For each variable retain only those attaining the least priority.
An internal node of a complete flip certificate uses two colours, so
this operation preserves all certificate sizes. At a trace root the
non-free variable guarantees that a monochromatic root uses the stated
root colour. A terminal root of that kind has no free variable.
-/

namespace Erdos77Bounds

open Finset

variable {V ι : Type*}

/-- A monochromatic hyperedge whose minimum is the free variable x. -/
structure LeafChoice (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (i : ι) (x : V) : Prop where
  valid : i ∈ I
  mem : x ∈ E i
  free : w x ≤ p
  mono : ∀ z ∈ E i, c z = c x
  least : ∀ z ∈ E i, w x ≤ w z

/-- Non-leaves and the lowest-priority leaf choices at each variable. -/
noncomputable def canonicalFamily (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (rank : V → ι → ℕ) : Finset ι := by
  classical
  exact I.filter fun i => ∀ x, LeafChoice I E c w p i x →
    ∀ j, LeafChoice I E c w p j x → rank x i ≤ rank x j

variable {I : Finset ι} {E : ι → Finset V} {c : V → Bool} {w : V → ℝ}
  {p : ℝ} {i j : ι} {x z : V} {b : Bool} {s h D H m : ℕ} {rank : V → ι → ℕ}

theorem mem_canonicalFamily :
    i ∈ canonicalFamily I E c w p rank ↔ i ∈ I ∧
      ∀ x, LeafChoice I E c w p i x → ∀ j, LeafChoice I E c w p j x →
        rank x i ≤ rank x j := by
  classical
  exact mem_filter

theorem canonicalFamily_subset : canonicalFamily I E c w p rank ⊆ I :=
  fun _ hi => (mem_canonicalFamily.mp hi).1

theorem LeafChoice.opp_empty (hx : LeafChoice I E c w p i x) :
    oppLabels E c i (c x) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hyE, hyc⟩ := mem_filter.mp hy
  exact hyc (hx.mono y hyE)

theorem LeafChoice.canFlip (hx : LeafChoice I E c w p i x) : CanFlip I E c w p x 1 := by
  have h := CanFlip.step i (c x) x (fun _ => 0) hx.valid hx.mem rfl hx.free
    (fun y hy _ => hx.least y hy) (fun y hy => by simp [hx.opp_empty] at hy)
  simpa only [hx.opp_empty, sum_empty, add_zero] using h

theorem LeafChoice.unique (hx : LeafChoice I E c w p i x) (hz : LeafChoice I E c w p i z)
    (hinj : ∀ a b, w a ≤ p → w b ≤ p → w a = w b → a = b) : x = z :=
  hinj x z hx.free hz.free (le_antisymm (hx.least z hz.mem) (hz.least x hx.mem))

theorem LeafChoice.winner (hx : LeafChoice I E c w p i x)
    (hinj : ∀ a b, w a ≤ p → w b ≤ p → w a = w b → a = b)
    (rank : V → ι → ℕ) :
    ∃ j, LeafChoice (canonicalFamily I E c w p rank) E c w p j x := by
  classical
  let A := I.filter fun k => LeafChoice I E c w p k x
  have hA : i ∈ A := mem_filter.mpr ⟨hx.valid, hx⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image A (rank x) ⟨i, hA⟩
  obtain ⟨hjI, hjx⟩ := mem_filter.mp hj
  have hkeep : j ∈ canonicalFamily I E c w p rank := by
    refine mem_canonicalFamily.mpr ⟨hjI, fun z hz k hk => ?_⟩
    obtain rfl := hjx.unique hz hinj
    exact hmin k (mem_filter.mpr ⟨hk.valid, hk⟩)
  exact ⟨j, hkeep, hjx.mem, hjx.free, hjx.mono, hjx.least⟩

/-- Replacing the leaf explanations preserves the size and output label. -/
theorem CanFlip.canonical (hf : CanFlip I E c w p x s)
    (hinj : ∀ a b, w a ≤ p → w b ≤ p → w a = w b → a = b)
    (rank : V → ι → ℕ) : CanFlip (canonicalFamily I E c w p rank) E c w p x s := by
  induction hf with
  | step i b x sizes hi hx hc hw hmin children ih =>
    subst b
    by_cases hmono : ∀ z ∈ E i, c z = c x
    · have hleaf : LeafChoice I E c w p i x :=
        ⟨hi, hx, hw, hmono, fun z hz => hmin z hz (hmono z hz)⟩
      obtain ⟨j, hj⟩ := hleaf.winner hinj rank
      rw [hleaf.opp_empty, sum_empty, add_zero]
      exact hj.canFlip
    have hkeep : i ∈ canonicalFamily I E c w p rank := by
      refine mem_canonicalFamily.mpr ⟨hi, fun z hz _ _ => ?_⟩
      exact (hmono fun a ha => (hz.mono a ha).trans (hz.mono x hx).symm).elim
    exact .step i (c x) x sizes hkeep hx rfl hw hmin ih

/-- A root that is monochromatic must have total size one. Since h>1,
that makes it terminal and hence ineligible as a leaf choice. -/
theorem trace_root_canonical {sizes : V → ℕ} (hi : i ∈ I)
    (hd : Dangerous E c w p i b) (hnf : ∃ z ∈ E i, p < w z) (hh : 1 < h)
    (hcase : h ≤ 1 + ∑ a ∈ oppLabels E c i b, sizes a ∨
      ∀ a ∈ E i, c a = b → p < w a) (rank : V → ι → ℕ) :
    i ∈ canonicalFamily I E c w p rank := by
  refine mem_canonicalFamily.mpr ⟨hi, fun x hx _ _ => ?_⟩
  obtain ⟨z, hz, hwz⟩ := hnf
  have heq : c x = b := (hx.mono z hz).symm.trans (hd z hz hwz)
  have hzero : oppLabels E c i b = ∅ := heq ▸ hx.opp_empty
  rw [hzero, sum_empty, add_zero] at hcase
  exact (hx.free.not_gt ((hcase.resolve_left hh.not_ge) x hx.mem heq)).elim

section

variable [DecidableEq V] {P : Finset V}

theorem LinearTrace.leafChoice (ht : LinearTrace I E c w p i b s P)
    (hp : Selected I E c w p i x) (hc : c x = b) (hsize : s = 1) :
    LeafChoice I E c w p i x := by
  cases ht with
  | node i b sizes roots sets hi hd pick children touch apart =>
    have hmono (z : V) (hz : z ∈ E i) : c z = c x := by
      rw [hc]
      by_contra hne
      have hy : z ∈ oppLabels E c i b := mem_filter.mpr ⟨hz, hne⟩
      have hpos := (children z hy).positive
      have hle : sizes z ≤ ∑ u ∈ oppLabels E c i b, sizes u :=
        single_le_sum (fun _ _ => Nat.zero_le _) hy
      omega
    exact ⟨hi, hp.mem, hp.free, hmono, fun z hz => hp.least z hz (hmono z hz)⟩

/-- The retained leaf excludes any earlier candidate passing its test
on all variables other than the attaching label. -/
theorem LinearTrace.no_earlier_leaf
    (ht : LinearTrace (canonicalFamily I E c w p rank) E c w p i b s P)
    (hp : Selected (canonicalFamily I E c w p rank) E c w p i x)
    (hc : c x = b) (hsize : s = 1)
    (hj : j ∈ I) (hxj : x ∈ E j) (hrank : rank x j < rank x i) :
    ¬ ∀ z ∈ (E j).erase x, c z = c x ∧ w x < w z := by
  intro hpass
  have hi := ht.leafChoice hp hc hsize
  obtain ⟨hiI, hmin⟩ := mem_canonicalFamily.mp hi.valid
  have hleaf : LeafChoice I E c w p i x := ⟨hiI, hi.mem, hi.free, hi.mono, hi.least⟩
  apply hrank.not_ge
  refine hmin x hleaf j ⟨hj, hxj, hi.free, ?_, ?_⟩
  · intro z hz
    by_cases he : z = x
    · exact congrArg c he
    exact (hpass z (mem_erase.mpr ⟨he, hz⟩)).1
  · intro z hz
    by_cases he : z = x
    · exact le_of_eq (congrArg w he.symm)
    exact (hpass z (mem_erase.mpr ⟨he, hz⟩)).2.le

end

variable [Fintype V] {y : Draw V}

/-- Ranks in the experiment with a permutation of label-index pairs. -/
noncomputable def leafRank [Fintype ι] (π : Equiv.Perm (V × ι)) (x : V) (i : ι) : ℕ :=
  (Fintype.equivFin (V × ι) (π (x,i))).val

theorem leafRank_injective [Fintype ι] (π : Equiv.Perm (V × ι)) (x : V) :
    Function.Injective (leafRank π x) := by
  intro i j h
  have he : (x, i) = (x, j) :=
    π.injective ((Fintype.equivFin (V × ι)).injective (Fin.ext h))
  exact congrArg Prod.snd he

/-- Distinct free variables have distinct ranks in the draw. -/
theorem drawWeight_inj_free (y : Draw V) (a b : V)
    (ha : drawWeight y a ≤ 1) (hb : drawWeight y b ≤ 1)
    (he : drawWeight y a = drawWeight y b) : a = b := by
  have ha' := (drawWeight_free y a).mp ha
  have hb' := (drawWeight_free y b).mp hb
  have hd : (Fintype.card V : ℝ) + 1 ≠ 0 := by positivity
  simp only [drawWeight, ha', hb', if_true, add_zero, div_left_inj' hd] at he
  apply y.2.2.injective
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  exact_mod_cast he

variable [DecidableEq V] {S : Finset V} {v : V} {aux : Finset V → Draw V → Prop}

/-- A charged trace admits a linear realization in the canonical family,
for every current assignment of priorities. Its support still contains v. -/
theorem traceAt.canonical (ht : traceAt I E h S y s)
    (hs : survives I E h aux (S.erase v) y)
    (hm : 1 ≤ m) (he : ∀ j ∈ I, (E j).card = m) (hD : D ≤ m) (hh : 1 < h)
    (hl : ¬ HeavyDanger (allowedCliques I E S) E y.1 (drawWeight y) 1 D)
    (hsp : TraceSparse (DangerFamily (allowedCliques I E S) E y.1 (drawWeight y) 1) H)
    (hsize : s ≤ H) (rank : V → ι → ℕ) :
    ∃ i b P, LinearTrace (canonicalFamily (allowedCliques I E S) E y.1 (drawWeight y) 1 rank)
        E y.1 (drawWeight y) 1 i b s P ∧
      P ⊆ S ∧ v ∈ P ∧ P.card = 1 + s * (m-1) ∧
      (s < h → ∀ x ∈ E i, y.1 x = b → 1 < drawWeight y x) := by
  obtain ⟨i, hi, b, sizes, hc, rfl, hcase⟩ := ht
  let A := allowedCliques I E S
  let J := canonicalFamily A E y.1 (drawWeight y) 1 rank
  have hsub : J ⊆ A := canonicalFamily_subset
  have hm' (j : ι) (hj : j ∈ A) : (E j).card = m := he j (mem_filter.mp hj).1
  have hnf := nonfree_of_no_heavy hl (fun j hj => hD.trans_eq (hm' j hj).symm)
  have hd := dangerous_of_children (sizes := sizes) (fun x hx => (hc x hx).2)
  have hiJ : i ∈ J := trace_root_canonical hi hd (hnf i hi b hd) hh hcase rank
  have hmono (F : Finset V) (hF : DangerFamily J E y.1 (drawWeight y) 1 F) :
      DangerFamily A E y.1 (drawWeight y) 1 F := by
    obtain ⟨j, hj, h⟩ := hF
    exact ⟨j, hsub hj, h⟩
  have hsp' : TraceSparse (DangerFamily J E y.1 (drawWeight y) 1) H :=
    ⟨fun F G hF hG => hsp.pair F G (hmono F hF) (hmono G hG),
     fun d F u z hlen hj => hsp.cycle d F u z hlen (fun j h => hmono _ (hj j h))⟩
  obtain ⟨P, hw⟩ := linear_of_children hsp' (fun j hj => hnf j (hsub hj)) hiJ hsize
    (fun x hx => (hc x hx).2.canonical (drawWeight_inj_free y) rank)
  have hw' := hw.reindex (J := A) fun _ hj _ => hsub hj
  obtain ⟨hP, hv⟩ := hw'.anchored hs hcase
  exact ⟨i, b, P, hw, hP, hv, hw'.card hm hm', fun hlt => hcase.resolve_left hlt.not_ge⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.CanFlip.canonical
#print axioms Erdos77Bounds.LinearTrace.no_earlier_leaf
#print axioms Erdos77Bounds.traceAt.canonical
