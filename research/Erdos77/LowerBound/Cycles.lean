import LinearTrace
import Experiment
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Counting loose cycles through a fixed variable

Begin with a hyperedge through the variable. Extend a walk for s−2
steps, retaining its endpoint and its set of visited hyperedges. The
last hyperedge meets both ends at two distinct variables, so we pay
the codegree for this choice. We keep only sets with the right support
size. Collisions between different generating walks are harmless.
-/

namespace Erdos77Bounds

open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

private def cycleNext (I : Finset ι) (E : ι → Finset V) (i : ι) : Finset ι :=
  (E i).biUnion fun x => I.filter fun j => x ∈ E j

private def cycleBridge (I : Finset ι) (E : ι → Finset V) (i j : ι) : Finset ι :=
  (E i).biUnion fun x => (E j).biUnion fun z =>
    if x ≠ z then I.filter fun k => x ∈ E k ∧ z ∈ E k else ∅

private def cycleWalks (I : Finset ι) (E : ι → Finset V) (i : ι) :
    ℕ → Finset (ι × Finset ι)
  | 0 => {(i, {i})}
  | t+1 => (cycleWalks I E i t).biUnion fun a =>
      (cycleNext I E a.1).image fun j => (j, insert j a.2)

private def rootedCycles (I : Finset ι) (E : ι → Finset V) (i : ι) (t : ℕ) :
    Finset (Finset ι) :=
  (cycleWalks I E i t).biUnion fun a =>
    (cycleBridge I E i a.1).image fun j => insert j a.2

/-- A finite cover of the loose cycles with s hyperedges through v. -/
def cycleFamily (I : Finset ι) (E : ι → Finset V) (v : V) (m s : ℕ) :
    Finset (Finset ι) :=
  ((I.filter fun i => v ∈ E i).biUnion fun i => rootedCycles I E i (s-2)).filter fun J =>
    J ⊆ I ∧ J.card = s ∧ v ∈ J.biUnion E ∧ (J.biUnion E).card = s * (m-1)

variable {I J : Finset ι} {E : ι → Finset V} {v : V} {i j : ι}
  {m s d D n t : ℕ}

theorem cycleFamily_spec (hj : J ∈ cycleFamily I E v m s) :
    J ⊆ I ∧ J.card = s ∧ v ∈ J.biUnion E ∧ (J.biUnion E).card = s * (m-1) :=
  (mem_filter.mp hj).2

private theorem cycleNext_card (hm : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hi : i ∈ I) : (cycleNext I E i).card ≤ m * d := by
  unfold cycleNext
  rw [← hm i hi]
  exact card_biUnion_le_card_mul _ _ _ fun x _ => hd x

private theorem cycleBridge_card (hm : ∀ i ∈ I, (E i).card = m)
    (hc : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ D)
    (hi : i ∈ I) (hj : j ∈ I) : (cycleBridge I E i j).card ≤ m^2 * D := by
  have h : m^2 * D = (E i).card * ((E j).card * D) := by
    rw [hm i hi, hm j hj, pow_two, Nat.mul_assoc]
  rw [h]
  unfold cycleBridge
  refine card_biUnion_le_card_mul _ _ _ fun x _ => card_biUnion_le_card_mul _ _ _ fun z _ => ?_
  split
  · exact hc x z (by assumption)
  · simp

private theorem cycleWalks_end (hi : i ∈ I) {a : ι × Finset ι}
    (ha : a ∈ cycleWalks I E i t) : a.1 ∈ I := by
  cases t with
  | zero =>
    rw [cycleWalks, mem_singleton] at ha
    exact ha.symm ▸ hi
  | succ t =>
    rw [cycleWalks] at ha
    obtain ⟨b, _, hb⟩ := mem_biUnion.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hx).1

private theorem cycleWalks_card (hm : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hi : i ∈ I) (t : ℕ) : (cycleWalks I E i t).card ≤ (m*d)^t := by
  induction t with
  | zero => simp [cycleWalks]
  | succ t ih =>
    rw [cycleWalks, pow_succ]
    refine le_trans (card_biUnion_le_card_mul _ _ (m*d) ?_) (Nat.mul_le_mul_right _ ih)
    exact fun _ ha => card_image_le.trans (cycleNext_card hm hd (cycleWalks_end hi ha))

private theorem rootedCycles_card (hm : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hc : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ D)
    (hi : i ∈ I) (t : ℕ) : (rootedCycles I E i t).card ≤ (m*d)^t * (m^2 * D) := by
  unfold rootedCycles
  refine le_trans (card_biUnion_le_card_mul _ _ (m^2 * D) ?_)
    (Nat.mul_le_mul_right _ (cycleWalks_card hm hd hi t))
  exact fun _ ha => card_image_le.trans (cycleBridge_card hm hc hi (cycleWalks_end hi ha))

/-- There is no factor s for the position of the pointed hyperedge.
We generate cycles with that hyperedge first. -/
theorem cycleFamily_card_nat (hm : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hc : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ D)
    (v : V) (s : ℕ) : (cycleFamily I E v m s).card ≤ d * (m*d)^(s-2) * (m^2 * D) := by
  unfold cycleFamily
  rw [Nat.mul_assoc d]
  apply le_trans (card_filter_le _ _)
  exact (card_biUnion_le_card_mul _ _ _ (fun i hi =>
    rootedCycles_card hm hd hc (mem_filter.mp hi).1 _)).trans (Nat.mul_le_mul_right _ (hd v))

theorem cycleFamily_card {d D : ℝ} (hm : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, ((I.filter fun i => x ∈ E i).card : ℝ) ≤ d)
    (hc : ∀ x z, x ≠ z → ((I.filter fun i => x ∈ E i ∧ z ∈ E i).card : ℝ) ≤ D)
    (hd0 : 0 ≤ d) (hD0 : 0 ≤ D) (v : V) (s : ℕ) :
    ((cycleFamily I E v m s).card : ℝ) ≤ d * (m*d)^(s-2) * ((m:ℝ)^2 * D) := by
  have h := cycleFamily_card_nat hm (fun x => Nat.le_floor (hd x))
    (fun x z hxz => Nat.le_floor (hc x z hxz)) v s
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul] at h'
  have hd' := Nat.floor_le hd0
  have hD' := Nat.floor_le hD0
  exact h'.trans (mul_le_mul
    (mul_le_mul hd' (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd'
      (Nat.cast_nonneg _)) _) (by positivity) hd0)
    (mul_le_mul_of_nonneg_left hD' (by positivity)) (by positivity) (by positivity))

variable {F : ℕ → Finset V} {u : ℕ → V} {z : V}

/-- The new hyperedge touches only its predecessor, with one extra
point of contact with the initial hyperedge at the final step. -/
private theorem cycle_inter (hc : LooseCycle n F u z) (k : ℕ) (hk : k < n) :
    (range (k+1)).biUnion F ∩ F (k+1) =
      if k+1 = n then {u k,z} else {u k} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hprev, hxk⟩ := mem_inter.mp hx
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hprev
    have hjk := mem_range.mp hj
    by_cases he : j = k
    · subst j
      have heq := (eq_singleton_iff_unique_mem.mp (hc.consecutive k hk)).2 x
        (mem_inter.mpr ⟨hxj, hxk⟩)
      split <;> simp [heq]
    by_cases he' : j = 0 ∧ k+1 = n
    · rw [he'.1] at hxj
      rw [he'.2] at hxk
      have heq := (eq_singleton_iff_unique_mem.mp hc.closing).2 x
        (mem_inter.mpr ⟨hxj, hxk⟩)
      rw [if_pos he'.2]
      simp [heq]
    exact (disjoint_left.mp (hc.no_chord j (k+1) (by omega) (by omega) (by omega))
      hxj hxk).elim
  · intro hx
    have hu : u k ∈ (range (k+1)).biUnion F ∩ F (k+1) := by
      obtain ⟨ha,hb⟩ := mem_inter.mp (eq_singleton_iff_unique_mem.mp (hc.consecutive k hk)).1
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), ha⟩, hb⟩
    split at hx
    · rename_i he
      rcases mem_insert.mp hx with rfl | hx
      · exact hu
      obtain rfl := mem_singleton.mp hx
      obtain ⟨ha,hb⟩ := mem_inter.mp (eq_singleton_iff_unique_mem.mp hc.closing).1
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), ha⟩, he.symm ▸ hb⟩
    · exact (mem_singleton.mp hx).symm ▸ hu

theorem LooseCycle.support_card (hc : LooseCycle n F u z)
    (hm : ∀ k, k ≤ n → (F k).card = m) :
    ((range (n+1)).biUnion F).card = (n+1) * (m-1) := by
  have step (k : ℕ) (hk : k < n) :
      ((range (k+1+1)).biUnion F).card + (if k+1 = n then 2 else 1) =
        ((range (k+1)).biUnion F).card + m := by
    have aux := card_union_add_card_inter ((range (k+1)).biUnion F) (F (k+1))
    rw [cycle_inter hc k hk, hm (k+1) hk, union_comm] at aux
    rw [range_add_one, biUnion_insert]
    split <;> rename_i h
    · rw [if_pos h, card_pair (hc.last_label k hk)] at aux
      exact aux
    · rw [if_neg h, card_singleton] at aux
      exact aux
  have pref (k : ℕ) (hk : k < n) :
      ((range (k+1)).biUnion F).card + k = (k+1)*m := by
    induction k with
    | zero =>
      rw [range_add_one, biUnion_insert, range_zero, biUnion_empty, union_empty, hm 0 (by omega)]
      simp
    | succ k ih =>
      have ih' := ih (by omega)
      have hs := step k (by omega)
      rw [if_neg hk.ne] at hs
      rw [Nat.succ_mul (k+1)]
      omega
  have hn := hc.length
  have hp := pref (n-1) (by omega)
  have hs := step (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp hs
  rw [if_pos rfl] at hs
  rw [Nat.mul_sub, Nat.mul_one, Nat.succ_mul]
  omega

private theorem mem_cycleWalks (f : ℕ → ι) (t : ℕ)
    (hf : ∀ j, j ≤ t → f j ∈ I)
    (ha : ∀ j, j < t → (E (f j) ∩ E (f (j+1))).Nonempty) :
    (f t, (range (t+1)).image f) ∈ cycleWalks I E (f 0) t := by
  induction t with
  | zero => simp [cycleWalks, range_add_one]
  | succ t ih =>
    rw [cycleWalks]
    refine mem_biUnion.mpr ⟨_, ih (fun j hj => hf j (by omega)) (fun j hj => ha j (by omega)),
      mem_image.mpr ⟨f (t+1), ?_, ?_⟩⟩
    · obtain ⟨x, hx⟩ := ha t (by omega)
      obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
      exact mem_biUnion.mpr ⟨x, hx₁, mem_filter.mpr ⟨hf _ le_rfl, hx₂⟩⟩
    · rw [range_add_one (n := t+1), image_insert]

/-- A cyclic walk whose final two connecting labels differ is generated
by first building a walk and then taking a codegree step. -/
private theorem mem_rootedCycles (f : ℕ → ι) (a : ℕ → V) (hn : 2 ≤ n)
    (hf : ∀ j, j ≤ n → f j ∈ I) (hend : f (n+1) = f 0)
    (ha : ∀ j, j ≤ n → a j ∈ E (f j) ∩ E (f (j+1)))
    (hne : a n ≠ a (n-1)) :
    (range (n+1)).image f ∈ rootedCycles I E (f 0) (n+1-2) := by
  have hw := mem_cycleWalks (I := I) (E := E) f (n-1)
    (fun j hj => hf j (by omega)) (fun j hj => ⟨a j, ha j (by omega)⟩)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hw
  unfold rootedCycles
  rw [show n+1-2 = n-1 by omega]
  refine mem_biUnion.mpr ⟨_, hw, mem_image.mpr ⟨f n, ?_, ?_⟩⟩
  · obtain ⟨hx, hx'⟩ := mem_inter.mp (ha n le_rfl)
    obtain ⟨hy, hy'⟩ := mem_inter.mp (ha (n-1) (by omega))
    rw [hend] at hx'
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hy'
    refine mem_biUnion.mpr ⟨a n, hx', mem_biUnion.mpr ⟨a (n-1), hy, ?_⟩⟩
    rw [if_pos hne]
    exact mem_filter.mpr ⟨hf n le_rfl, hx, hy'⟩
  · rw [range_add_one (n := n), image_insert]

private def cycleStep (n j : ℕ) := if j = n then 0 else j+1

private def cycleLabel (n : ℕ) (u : ℕ → V) (z : V) (j : ℕ) :=
  if j = n then z else u j

private theorem cycleLabel_mem (hc : LooseCycle n F u z) (j : ℕ) (hj : j ≤ n) :
    cycleLabel n u z j ∈ F j ∩ F (cycleStep n j) := by
  by_cases he : j = n
  · subst j
    rw [cycleLabel, if_pos rfl, cycleStep, if_pos rfl, inter_comm, hc.closing]
    exact mem_singleton_self _
  · rw [cycleLabel, if_neg he, cycleStep, if_neg he, hc.consecutive j (by omega)]
    exact mem_singleton_self _

private theorem cycleLabel_inj (hc : LooseCycle n F u z) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n)
    (hne : i ≠ j) : cycleLabel n u z i ≠ cycleLabel n u z j := by
  unfold cycleLabel
  split <;> split
  · omega
  · exact (hc.last_label j (by omega)).symm
  · exact hc.last_label i (by omega)
  · exact fun he => hne (hc.labels (show i < n by omega) (show j < n by omega) he)

/-- Rotate the cycle until its hyperedge at position a is first. -/
private theorem cycle_rotate (hc : LooseCycle n F u z)
    (f : ℕ → ι) (hf : ∀ j, j ≤ n → f j ∈ I) (he : ∀ j, j ≤ n → E (f j) = F j)
    (a : ℕ) (ha : a ≤ n) :
    (range (n+1)).image f ∈ rootedCycles I E (f a) (n+1-2) := by
  let r (j : ℕ) := if a+j ≤ n then a+j else a+j-(n+1)
  have hr (j : ℕ) (hj : j ≤ n+1) : r j ≤ n := by unfold r; split <;> omega
  have hr0 : r 0 = a := by simp [r, ha]
  have hrn : r (n+1) = a := by unfold r; split <;> omega
  have hstep (j : ℕ) (hj : j ≤ n) : r (j+1) = cycleStep n (r j) := by
    unfold r cycleStep
    split_ifs <;> omega
  have himage : (range (n+1)).image (fun j => f (r j)) = (range (n+1)).image f := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨r j, mem_range.mpr (Nat.lt_succ_of_le
        (hr j (mem_range.mp hj).le)), rfl⟩
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have hjn := mem_range.mp hj
      by_cases haj : a ≤ j
      · refine mem_image.mpr ⟨j-a, mem_range.mpr (by omega), congrArg f ?_⟩
        unfold r
        split <;> omega
      · refine mem_image.mpr ⟨j+n+1-a, mem_range.mpr (by omega), congrArg f ?_⟩
        unfold r
        split <;> omega
  have hn := hc.length
  have hmem (j : ℕ) (hj : j ≤ n) :
      cycleLabel n u z (r j) ∈ E (f (r j)) ∩ E (f (r (j+1))) := by
    rw [he _ (hr j (by omega)), he _ (hr (j+1) (by omega)), hstep j hj]
    exact cycleLabel_mem hc _ (hr j (by omega))
  have hne : r n ≠ r (n-1) := by unfold r; split_ifs <;> omega
  have h := mem_rootedCycles (I := I) (E := E) (fun j => f (r j))
    (fun j => cycleLabel n u z (r j)) hn
    (fun j hj => hf _ (hr j (by omega))) (by rw [hrn, hr0]) hmem
    (cycleLabel_inj hc _ _ (hr n (by omega)) (hr (n-1) (by omega)) hne)
  rw [himage, hr0] at h
  exact h

variable {S : Finset V} {c : V → Bool} {w : V → ℝ} {p : ℝ} {H : ℕ}

omit [DecidableEq ι] in
/-- A dangerous loose cycle lost upon erasing v contains v. -/
theorem cycle_through_erased
    (herase : TraceSparse (DangerFamily (allowedCliques I E (S.erase v)) E c w p) H)
    (hlen : n+1 ≤ H)
    (hall : ∀ j, j ≤ n → DangerFamily (allowedCliques I E S) E c w p (F j))
    (hc : LooseCycle n F u z) : ∃ a ≤ n, v ∈ F a := by
  by_contra! hmiss
  refine herase.cycle n F u z hlen (fun j hj => ?_) hc
  obtain ⟨i, hi, b, he, hd⟩ := hall j hj
  obtain ⟨hiI, hiS⟩ := mem_filter.mp hi
  refine ⟨i, mem_filter.mpr ⟨hiI, ?_⟩, b, he, hd⟩
  intro x hx
  refine mem_erase.mpr ⟨?_, hiS hx⟩
  intro h
  exact hmiss j hj (he ▸ h ▸ hx)

/-- The finite cycle family covers every newly forbidden loose cycle. -/
theorem cycleFamily_cover (hm : ∀ i ∈ I, (E i).card = m)
    (herase : TraceSparse (DangerFamily (allowedCliques I E (S.erase v)) E c w p) H)
    (hlen : n+1 ≤ H)
    (hall : ∀ j, j ≤ n → DangerFamily (allowedCliques I E S) E c w p (F j))
    (hc : LooseCycle n F u z) :
    ∃ J ∈ cycleFamily I E v m (n+1), J.biUnion E ⊆ S ∧
      ∀ i ∈ J, ∃ b, Dangerous E c w p i b := by
  obtain ⟨a, ha, hv⟩ := cycle_through_erased herase hlen hall hc
  obtain ⟨i₀, _⟩ := hall 0 (Nat.zero_le n)
  let _ : Nonempty ι := ⟨i₀⟩
  have hindices : ∀ j, j ≤ n → ∃ i : ι,
      i ∈ I ∧ E i ⊆ S ∧ E i = F j ∧ ∃ b, Dangerous E c w p i b := by
    intro j hj
    obtain ⟨i, hi, b, he, hd⟩ := hall j hj
    obtain ⟨hiI, hiS⟩ := mem_filter.mp hi
    exact ⟨i, hiI, hiS, he, b, hd⟩
  choose! f hf using hindices
  let J := (range (n+1)).image f
  have he (j : ℕ) (hj : j ≤ n) : E (f j) = F j := (hf j hj).2.2.1
  have hF (j : ℕ) (hj : j ≤ n) : (F j).card = m := by
    rw [← he j hj, hm _ (hf j hj).1]
  have hJ (i : ι) (hi : i ∈ J) : i ∈ I ∧ E i ⊆ S ∧ ∃ b, Dangerous E c w p i b := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨hI, hS, _, hd⟩ := hf j (Nat.le_of_lt_succ (mem_range.mp hj))
    exact ⟨hI, hS, hd⟩
  have hcard : J.card = n+1 := by
    unfold J
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro j hj k hk heq
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    exact hc.distinct hj' hk' ((he j hj').symm.trans ((congrArg E heq).trans (he k hk')))
  have hsup : J.biUnion E = (range (n+1)).biUnion F := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨j, hj, he j (Nat.le_of_lt_succ (mem_range.mp hj)) ▸ hxi⟩
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      refine mem_biUnion.mpr ⟨f j, mem_image_of_mem f hj, ?_⟩
      rwa [he j (Nat.le_of_lt_succ (mem_range.mp hj))]
  refine ⟨J, mem_filter.mpr ⟨?_, fun i hi => (hJ i hi).1, hcard, ?_, ?_⟩,
    biUnion_subset_iff_forall_subset.mpr (fun i hi => (hJ i hi).2.1),
    fun i hi => (hJ i hi).2.2⟩
  · exact mem_biUnion.mpr ⟨f a, mem_filter.mpr ⟨(hf a ha).1, (he a ha).symm ▸ hv⟩,
      cycle_rotate hc f (fun j hj => (hf j hj).1) he a ha⟩
  · rw [hsup]
    exact mem_biUnion.mpr ⟨a, mem_range.mpr (Nat.lt_succ_of_le ha), hv⟩
  · rw [hsup]
    exact hc.support_card hF

end Erdos77Bounds

#print axioms Erdos77Bounds.cycleFamily_card
#print axioms Erdos77Bounds.LooseCycle.support_card
#print axioms Erdos77Bounds.cycleFamily_cover
