import TraceSize
import TraceRoute
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Extracting linear trees from complete recolouring certificates

The support S of a tree is the union of its variables. At a node each
child support meets the node in its attaching label alone. Distinct
child supports are disjoint. Both facts follow from the pair and cycle
exclusions, applied to the routes from the node to these supports.
-/

namespace Erdos77Bounds

open Finset

variable {V ι : Type*} [DecidableEq V]

/-- The family of all dangerous hyperedges. -/
def DangerFamily (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (F : Finset V) : Prop :=
  ∃ i ∈ I, ∃ b : Bool, E i = F ∧ Dangerous E c w p i b

/-- The free variable of minimum weight chosen by a non-root node. -/
structure Selected (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (i : ι) (x : V) : Prop where
  valid : i ∈ I
  mem : x ∈ E i
  free : w x ≤ p
  least : ∀ y ∈ E i, c y = c x → w x ≤ w y

/-- A linear tree records the index and colour at its root, its number
of nodes and its support. There is one child for each opposite label. -/
inductive LinearTrace (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) : ι → Bool → ℕ → Finset V → Prop where
  | node (i : ι) (b : Bool) (sizes : V → ℕ) (roots : V → ι) (sets : V → Finset V)
      (hi : i ∈ I) (hd : Dangerous E c w p i b)
      (pick : ∀ x ∈ oppLabels E c i b, Selected I E c w p (roots x) x)
      (children : ∀ x ∈ oppLabels E c i b,
        LinearTrace I E c w p (roots x) (c x) (sizes x) (sets x))
      (touch : ∀ x ∈ oppLabels E c i b, E i ∩ sets x = {x})
      (apart : (↑(oppLabels E c i b) : Set V).PairwiseDisjoint sets) :
      LinearTrace I E c w p i b (1 + ∑ x ∈ oppLabels E c i b, sizes x)
        (E i ∪ (oppLabels E c i b).biUnion sets)

variable {I : Finset ι} {E : ι → Finset V} {c : V → Bool}
  {w : V → ℝ} {p : ℝ} {i j : ι} {b : Bool} {x : V} {S R : Finset V}
  {L s D h m : ℕ} {sizes : V → ℕ}

theorem LinearTrace.root (ht : LinearTrace I E c w p i b s S) :
    i ∈ I ∧ Dangerous E c w p i b ∧ E i ⊆ S := by
  cases ht with
  | node _ _ _ _ _ hi hd => exact ⟨hi, hd, subset_union_left⟩

theorem LinearTrace.family (ht : LinearTrace I E c w p i b s S) :
    DangerFamily I E c w p (E i) :=
  ⟨i, ht.root.1, b, rfl, ht.root.2.1⟩

theorem LinearTrace.positive (ht : LinearTrace I E c w p i b s S) : 0 < s := by
  cases ht with
  | node => exact Nat.add_pos_left Nat.one_pos _

private lemma root_touch (ht : LinearTrace I E c w p i b s S)
    (hx : x ∈ E i) (hxR : x ∈ R) (htouch : R ∩ S = {x}) : R ∩ E i = {x} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hxR, hx⟩, fun y hy => ?_⟩
  obtain ⟨hyR, hyi⟩ := mem_inter.mp hy
  exact (eq_singleton_iff_unique_mem.mp htouch).2 y
    (mem_inter.mpr ⟨hyR, ht.root.2.2 hyi⟩)

/-- From a parent R to any variable z in a child support one can walk
along at most s attachments. At distance one the endpoint is the
child's own root. -/
theorem LinearTrace.route (ht : LinearTrace I E c w p i b s S)
    (hR : DangerFamily I E c w p R) (hadj : R ∩ E i = {x}) (hc : c x = b)
    (z : V) (hz : z ∈ S) :
    ∃ n ≤ s, ∃ A, z ∈ A ∧ TraceRoute (DangerFamily I E c w p) R A x n ∧
      (n = 1 → A = E i) := by
  induction ht generalizing R x with
  | node i b sizes roots sets hi hd pick children touch apart ih =>
    have hr : DangerFamily I E c w p (E i) := ⟨i, hi, b, rfl, hd⟩
    rcases mem_union.mp hz with h | h
    · exact ⟨1, Nat.le_add_right _ _, E i, h, TraceRoute.direct hR hr hadj, fun _ => rfl⟩
    obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp h
    have hey := root_touch (children y hy) (pick y hy).mem
      (mem_filter.mp hy).1 (touch y hy)
    obtain ⟨n, hn, A, hA, ha, _⟩ := ih y hy hr hey rfl hyz
    have hne : x ≠ y := fun h => (mem_filter.mp hy).2 (h ▸ hc)
    have hsize : sizes y ≤ ∑ u ∈ oppLabels E c i b, sizes u :=
      single_le_sum (fun _ _ => Nat.zero_le _) hy
    have hpos : 0 < n := by
      obtain ⟨_, _, _, hpos, _⟩ := ha
      exact hpos
    exact ⟨n+1, by omega, A, hA, ha.cons hR hadj hne, fun h => by omega⟩

/-- A child cannot be the same hyperedge as its parent, since their
non-free variables are required to have opposite colours. -/
private lemma adjacent_inter (hs : TraceSparse (DangerFamily I E c w p) L)
    (hnf : ∀ k ∈ I, ∀ d : Bool, Dangerous E c w p k d → ∃ z ∈ E k, p < w z)
    (hi : i ∈ I) (hd : Dangerous E c w p i b) (hx : x ∈ oppLabels E c i b)
    (hp : Selected I E c w p j x) (ht : LinearTrace I E c w p j (c x) s S) :
    E i ∩ E j = {x} := by
  obtain ⟨hxi, hxc⟩ := mem_filter.mp hx
  have hne : E i ≠ E j := by
    intro he
    obtain ⟨z, hz, hzw⟩ := hnf i hi b hd
    exact hxc ((ht.root.2.1 z (he ▸ hz) hzw).symm.trans (hd z hz hzw))
  have hpair := hs.pair _ _ ⟨i, hi, b, rfl, hd⟩ ht.family hne
  have hmem : x ∈ E i ∩ E j := mem_inter.mpr ⟨hxi, hp.mem⟩
  exact eq_singleton_iff_unique_mem.mpr ⟨hmem, fun y hy => card_le_one.mp hpair y hy x hmem⟩

private lemma join_linear (hs : TraceSparse (DangerFamily I E c w p) L)
    (hnf : ∀ k ∈ I, ∀ d : Bool, Dangerous E c w p k d → ∃ z ∈ E k, p < w z)
    (hi : i ∈ I) (hlen : 1 + ∑ y ∈ oppLabels E c i b, sizes y ≤ L)
    (hc : ∀ y ∈ oppLabels E c i b, ∃ k T, Selected I E c w p k y ∧
      LinearTrace I E c w p k (c y) (sizes y) T) :
    ∃ S, LinearTrace I E c w p i b (1 + ∑ y ∈ oppLabels E c i b, sizes y) S := by
  classical
  let _ : Nonempty ι := ⟨i⟩
  choose! roots sets ht using hc
  have hd : Dangerous E c w p i b :=
    dangerous_iff_opp_free.mpr fun y hy => (ht y hy).1.free
  have hr : DangerFamily I E c w p (E i) := ⟨i, hi, b, rfl, hd⟩
  have hadj (y : V) (hy : y ∈ oppLabels E c i b) : E i ∩ E (roots y) = {y} :=
    adjacent_inter hs hnf hi hd hy (ht y hy).1 (ht y hy).2
  have reach (y : V) (hy : y ∈ oppLabels E c i b) (z : V) (hz : z ∈ sets y) :=
    (ht y hy).2.route hr (hadj y hy) rfl z hz
  refine ⟨_, .node i b sizes roots sets hi hd (fun y hy => (ht y hy).1)
    (fun y hy => (ht y hy).2) ?_ ?_⟩
  · intro y hy
    have hyS := (ht y hy).2.root.2.2 (ht y hy).1.mem
    refine eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨(mem_filter.mp hy).1, hyS⟩, fun z hz => ?_⟩
    obtain ⟨hzi, hzS⟩ := mem_inter.mp hz
    obtain ⟨n, hn, A, hA, hp, hfirst⟩ := reach y hy z hzS
    by_cases h : n = 1
    · rw [hfirst h] at hA
      exact (eq_singleton_iff_unique_mem.mp (hadj y hy)).2 z (mem_inter.mpr ⟨hzi, hA⟩)
    have hsize : sizes y ≤ ∑ u ∈ oppLabels E c i b, sizes u :=
      single_le_sum (fun _ _ => Nat.zero_le _) hy
    have hpos : 0 < n := by
      obtain ⟨_, _, _, hpos, _⟩ := hp
      exact hpos
    exact (disjoint_left.mp (hp.disjoint_start hs (by omega) (by omega)) hzi hA).elim
  · intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hzx hzy
    obtain ⟨n, hn, A, hA, ha, _⟩ := reach x hx z hzx
    obtain ⟨m, hm, B, hB, hb, _⟩ := reach y hy z hzy
    have hsub : ({x,y} : Finset V) ⊆ oppLabels E c i b := by
      intro t ht'
      rcases mem_insert.mp ht' with rfl | ht'
      · exact hx
      · obtain rfl := mem_singleton.mp ht'
        exact hy
    have hsize := sum_le_sum_of_subset (f := sizes) hsub
    rw [sum_pair hne] at hsize
    exact disjoint_left.mp (ha.separate hb hne hs (by omega)) hA hB

/-- Complete certificates of bounded size have a linear realization. -/
theorem CanFlip.linear (hf : CanFlip I E c w p x s)
    (hs : TraceSparse (DangerFamily I E c w p) L)
    (hnf : ∀ k ∈ I, ∀ d : Bool, Dangerous E c w p k d → ∃ z ∈ E k, p < w z)
    (hlen : s ≤ L) :
    ∃ k T, Selected I E c w p k x ∧ LinearTrace I E c w p k (c x) s T := by
  induction hf with
  | step i b x sizes hi hx hc hw hmin children ih =>
    obtain ⟨T, ht⟩ := join_linear hs hnf hi hlen (fun y hy => ih y hy (by
      have hsize : sizes y ≤ ∑ u ∈ oppLabels E c i b, sizes u :=
        single_le_sum (fun _ _ => Nat.zero_le _) hy
      omega))
    subst b
    exact ⟨i, T, ⟨hi, hx, hw, hmin⟩, ht⟩

/-- Each further node adds exactly m-1 previously unused variables. -/
theorem LinearTrace.card (ht : LinearTrace I E c w p i b s S)
    (hm : 1 ≤ m) (he : ∀ k ∈ I, (E k).card = m) :
    S.card = 1 + s * (m-1) := by
  induction ht with
  | node i b sizes roots sets hi hd pick children touch apart ih =>
    let Y := oppLabels E c i b
    have hI : E i ∩ Y.biUnion sets = Y := by
      rw [inter_biUnion]
      ext z
      constructor
      · intro hz
        obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
        rw [touch y hy] at hyz
        exact (mem_singleton.mp hyz).symm ▸ hy
      · intro hz
        exact mem_biUnion.mpr ⟨z, hz, (touch z hz).symm ▸ mem_singleton_self _⟩
    have hsum : (Y.biUnion sets).card = Y.card + (∑ x ∈ Y, sizes x) * (m-1) := by
      rw [card_biUnion apart]
      calc
        _ = ∑ x ∈ Y, (1 + sizes x * (m-1)) := sum_congr rfl ih
        _ = _ := by rw [sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul, mul_one]
    have hc := card_union_add_card_inter (E i) (Y.biUnion sets)
    rw [hI, hsum, he i hi] at hc
    change (E i ∪ Y.biUnion sets).card = 1 + (1 + ∑ x ∈ Y, sizes x) * (m-1)
    rw [add_mul, one_mul]
    omega

theorem linear_of_children (hs : TraceSparse (DangerFamily I E c w p) L)
    (hnf : ∀ k ∈ I, ∀ d : Bool, Dangerous E c w p k d → ∃ z ∈ E k, p < w z)
    (hi : i ∈ I) (hlen : 1 + ∑ y ∈ oppLabels E c i b, sizes y ≤ L)
    (hc : ∀ y ∈ oppLabels E c i b, CanFlip I E c w p y (sizes y)) :
    ∃ S, LinearTrace I E c w p i b (1 + ∑ y ∈ oppLabels E c i b, sizes y) S := by
  refine join_linear hs hnf hi hlen fun y hy => (hc y hy).linear hs hnf ?_
  have hsize : sizes y ≤ ∑ u ∈ oppLabels E c i b, sizes u :=
    single_le_sum (fun _ _ => Nat.zero_le _) hy
  omega

omit [DecidableEq V] in
theorem nonfree_of_no_heavy (hheavy : ¬ HeavyDanger I E c w p D)
    (he : ∀ k ∈ I, D ≤ (E k).card)
    (i : ι) (hi : i ∈ I) (b : Bool) (hd : Dangerous E c w p i b) :
    ∃ z ∈ E i, p < w z := by
  by_contra! hall
  exact hheavy ⟨i, hi, b, hd, (he i hi).trans_eq (card_filter_eq_iff.mpr hall).symm⟩

/-- Deterministic reduction to the five obstruction classes. The
pair and loose-cycle exclusions are the two fields of TraceSparse. -/
theorem colour_of_no_linear_traces (hD : 0 < D)
    (he : ∀ k ∈ I, D ≤ (E k).card) (hheavy : ¬ HeavyDanger I E c w p D)
    (hL : 1 + D * (h-1) ≤ L) (hs : TraceSparse (DangerFamily I E c w p) L)
    (hshort : ∀ i b s S, LinearTrace I E c w p i b s S → s < h →
      ¬ ∀ x ∈ E i, c x = b → p < w x)
    (hlarge : ∀ i b s S, LinearTrace I E c w p i b s S → h ≤ s →
      s ≤ 1 + D * (h-1) → False) :
    ∃ d : V → Bool, ∀ i ∈ I, ∀ b : Bool, ∃ x ∈ E i, d x ≠ b := by
  have hnf := nonfree_of_no_heavy hheavy he
  refine colour_of_no_bounded_traces (h := h) hheavy ?_ ?_
  · rintro ⟨i, hi, b, sizes, hc, hsize, hterm⟩
    have hlow := Nat.mul_le_mul_right (h-1) (show 1 ≤ D from hD)
    rw [one_mul] at hlow
    obtain ⟨S, ht⟩ := linear_of_children (sizes := sizes) (b := b) hs hnf hi (by omega) hc
    exact hshort i b _ S ht hsize hterm
  · rintro ⟨i, hi, b, sizes, hc, hsize, hupper⟩
    obtain ⟨S, ht⟩ := linear_of_children hs hnf hi (hupper.trans hL) (fun y hy => (hc y hy).2)
    exact hlarge i b _ S ht hsize hupper

end Erdos77Bounds

#print axioms Erdos77Bounds.CanFlip.linear
#print axioms Erdos77Bounds.LinearTrace.card
#print axioms Erdos77Bounds.colour_of_no_linear_traces
