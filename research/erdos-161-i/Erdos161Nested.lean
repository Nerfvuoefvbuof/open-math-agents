/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Triples meeting distinct nested cliques
@Nerfvuoefvbuof with Codex
-/
import Erdos161Common

open Finset Common161
open scoped Classical
namespace Nested161

variable {α ι : Type*}
set_option maxHeartbeats 800000

/-- Prefer a smaller set if the drop in total clique number pays for it. -/
theorem optimize (E : ι → α → α → Prop) (I : Finset ι)
    (S : Finset α) (L : ℕ) (hl : 1 ≤ L) :
    ∃ W ⊆ S,
      S.card ≤ W.card * L^(4*(potential E I S - potential E I W)) ∧
      ∀ U ⊆ W, U.card * L^(4*(potential E I W - potential E I U)) ≤ W.card := by
  let score := fun U : Finset α => U.card * L^(4*(potential E I S - potential E I U))
  obtain ⟨W,hw,hmax⟩ := exists_max_image S.powerset score ⟨S,mem_powerset.mpr Subset.rfl⟩
  have sub := mem_powerset.mp hw
  refine ⟨W,sub,?_,?_⟩
  · simpa [score] using hmax S (mem_powerset.mpr Subset.rfl)
  · intro U hu
    have h := hmax U (mem_powerset.mpr (hu.trans sub))
    have hm := potential_mono E I sub
    have hn := potential_mono E I hu
    unfold score at h
    rw [show 4*(potential E I S - potential E I U) =
        4*(potential E I W - potential E I U) + 4*(potential E I S - potential E I W)
        by omega, pow_add, ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos (by omega) _)

variable [DecidableEq α]

/-- Retain just the fixed-graph restrictions of a run, starting from W. -/
inductive Trace (E : ι → α → α → Prop) (I : Finset ι) (W : Finset α) :
    ℕ → Finset α → Prop
  | start : Trace E I W 0 W
  | step {k U i x} : Trace E I W k U → i ∈ I → x ∈ U →
      Trace E I W (k+1) (nb (E i) U x)

theorem trace_drop {E : ι → α → α → Prop} {I : Finset ι}
    {W U : Finset α} {k : ℕ} (h : Trace E I W k U) :
    U ⊆ W ∧ k + potential E I U ≤ potential E I W := by
  induction h with
  | start => exact ⟨Subset.rfl, by omega⟩
  | step _ hi hx ih =>
    have hd := potential_drop E hi hx
    exact ⟨(filter_subset _ _).trans ih.1, by omega⟩

theorem tiny {E : ι → α → α → Prop} {I : Finset ι}
    {W U : Finset α} {k L : ℕ} (hl : 1 ≤ L)
    (good : ∀ V ⊆ W, V.card * L^(4*(potential E I W - potential E I V)) ≤ W.card)
    (h : Trace E I W k U) : U.card * L^(4*k) ≤ W.card := by
  obtain ⟨hu,hd⟩ := trace_drop h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by omega))).trans (good U hu)

/-- A fixed list of at most d bad vertices per later vertex, plus at
    most e per pair of later vertices. Lists may overlap arbitrarily. -/
noncomputable def excluded (C : α → Finset α) (R : α → α → Finset α)
    (T : Finset α) : Finset α :=
  T.biUnion fun y => C y ∪ T.biUnion (R y)

theorem excluded_le {C : α → Finset α} {R : α → α → Finset α}
    {T : Finset α} {d e : ℕ}
    (hc : ∀ y ∈ T, (C y).card ≤ d)
    (hr : ∀ y ∈ T, ∀ z ∈ T, (R y z).card ≤ e) :
    (excluded C R T).card ≤ T.card * (d+T.card*e) := by
  unfold excluded
  apply le_trans card_biUnion_le
  have ha : ∀ y ∈ T, (C y ∪ T.biUnion (R y)).card ≤ d+T.card*e := by
    intro y hy
    apply le_trans (card_union_le _ _)
    refine Nat.add_le_add (hc y hy) (card_biUnion_le.trans ?_)
    simpa using (sum_le_sum (hr y hy))
  simpa using sum_le_sum ha

/-- Backward selection leaves h vertices in each block and avoids every
    forbidden list attached to later retained vertices and pairs. -/
theorem thin (m h d e : ℕ) (A : ℕ → Finset α)
    (C : ℕ → ℕ → α → Finset α) (R : ℕ → ℕ → α → α → Finset α)
    (size : ∀ i < m, h + m * (h * (d+h*e)) ≤ (A i).card)
    (hc : ∀ i j, i < j → j < m → ∀ y ∈ A j, (C i j y).card ≤ d)
    (hr : ∀ i j, i < j → j < m → ∀ y ∈ A j, ∀ z ∈ A j, (R i j y z).card ≤ e) :
    ∃ B : ℕ → Finset α, (∀ i < m, B i ⊆ A i ∧ (B i).card = h) ∧
      ∀ i j, i < j → j < m → ∀ x ∈ B i, ∀ y ∈ B j,
        x ∉ C i j y ∧ ∀ z ∈ B j, x ∉ R i j y z := by
  induction m generalizing A C R with
  | zero => exact ⟨fun _ => ∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨B,hb,havoid⟩ := ih (fun i => A (i+1)) (fun i j => C (i+1) (j+1))
      (fun i j => R (i+1) (j+1))
      (by
        intro i hi
        apply le_trans _ (size (i+1) (by omega))
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      (fun i j hij hj => hc _ _ (by omega) (by omega))
      (fun i j hij hj => hr _ _ (by omega) (by omega))
    let bad := fun j => excluded (C 0 (j+1)) (R 0 (j+1)) (B j)
    let U := (range m).biUnion bad
    have hu : U.card ≤ m * (h * (d+h*e)) := by
      have each : ∀ j ∈ range m, (bad j).card ≤ h*(d+h*e) := by
        intro j hj
        obtain ⟨sub,count⟩ := hb j (mem_range.mp hj)
        unfold bad
        rw [← count]
        apply excluded_le
        · exact fun y hy => hc 0 (j+1) (by omega) (by simpa using mem_range.mp hj) y (sub hy)
        · exact fun y hy z hz => hr 0 (j+1) (by omega) (by simpa using mem_range.mp hj)
            y (sub hy) z (sub hz)
      exact card_biUnion_le.trans (by simpa using sum_le_sum each)
    have room : h ≤ (A 0 \ U).card := by
      have h0 := size 0 (by omega)
      rw [Nat.succ_mul] at h0
      have : (A 0).card ≤ (A 0 \ U).card + U.card := card_le_card_sdiff_add_card
      omega
    obtain ⟨S,hs,hn⟩ := exists_subset_card_eq room
    refine ⟨fun i => match i with | 0 => S | j+1 => B j,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hs.trans sdiff_subset,hn⟩
      | succ i => exact hb i (by omega)
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | succ i => exact havoid i j (by omega) (by omega)
        | zero =>
          intro x hx y hy
          have ha : x ∉ bad j := fun he =>
            (mem_sdiff.mp (hs hx)).2 (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),he⟩)
          refine ⟨fun he => ha (mem_biUnion.mpr ⟨y,hy,mem_union_left _ he⟩),?_⟩
          exact fun z hz he => ha (mem_biUnion.mpr
            ⟨y,hy,mem_union_right _ (mem_biUnion.mpr ⟨z,hz,he⟩)⟩)

/-- From the lists to the actual three-block and reverse colors. -/
theorem all_blue (m h d e : ℕ) (A : ℕ → Finset α)
    (C : ℕ → ℕ → α → Finset α) (R : ℕ → ℕ → α → α → Finset α)
    (blue : α → α → α → Prop)
    (size : ∀ i < m, h + m * (h * (d+h*e)) ≤ (A i).card)
    (hc : ∀ i j, i < j → j < m → ∀ y ∈ A j, (C i j y).card ≤ d)
    (hr : ∀ i j, i < j → j < m → ∀ y ∈ A j, ∀ z ∈ A j, (R i j y z).card ≤ e)
    (forward : ∀ i j k, i < j → j < k → k < m → ∀ x ∈ A i, ∀ y ∈ A j,
      ∀ z ∈ A k, x ∉ C i j y → blue x y z)
    (reverse : ∀ i j, i < j → j < m → ∀ x ∈ A i, ∀ y ∈ A j,
      ∀ z ∈ A j, y ≠ z → x ∉ R i j y z → blue x y z) :
    ∃ B : ℕ → Finset α, (∀ i < m, B i ⊆ A i ∧ (B i).card = h) ∧
      (∀ i j k, i < j → j < k → k < m → ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, blue x y z) ∧
      (∀ i j, i < j → j < m → ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B j, y ≠ z → blue x y z) := by
  obtain ⟨B,hb,hf⟩ := thin m h d e A C R size hc hr
  refine ⟨B,hb,?_,?_⟩
  · intro i j k ij jk km x hx y hy z hz
    exact forward i j k ij jk km x ((hb i (by omega)).1 hx)
      y ((hb j (by omega)).1 hy) z ((hb k km).1 hz)
      (hf i j ij (by omega) x hx y hy).1
  · intro i j ij jm x hx y hy z hz ne
    exact reverse i j ij jm x ((hb i (by omega)).1 hx) y ((hb j jm).1 hy)
      z ((hb j jm).1 hz) ne ((hf i j ij jm x hx y hy).2 z hz)


omit [DecidableEq α] in
/-- If every 13-subset fails to be contained, the bad list is short. -/
theorem short {A C : Finset α} (h : C ⊆ A)
    (safe : ∀ T ⊆ A, T.card = 13 → ¬ T ⊆ C) : C.card ≤ 12 := by
  by_contra! hc
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show 13 ≤ C.card by omega)
  exact safe T (ht.trans h) he ht

theorem room {m h : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) :
    h + m * (h * (24 + h * 12)) ≤ 64*m*h^2 ∧
    h + m * (h * (24 + h * 0)) ≤ 64*m*h ∧
    24*m*h ≤ 64*m*h^2 := by
  have a : h ≤ m*h := by simpa using Nat.mul_le_mul_right h hm
  have b : m*h ≤ m*h^2 := Nat.mul_le_mul_left _ (by nlinarith)
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem witness26 : 5*((3:ℕ)*23+1)+Nine161.H 11 = 515 ∧
    515 < (572:ℕ) ∧ (17:ℕ)*243 < 5000 := by decide


/-- A low-cost h-subset: at each choice there are still at least b
    candidates. The loss estimate uses integer products only. -/
theorem cheap (cost : α → ℕ) (b W h : ℕ) (S : Finset α)
    (hb : 0 < b) (hs : b+h ≤ S.card) (hw : ∑ x ∈ S, cost x ≤ W) :
    ∃ T ⊆ S, T.card = h ∧ b * (∑ x ∈ T, cost x) ≤ h*W := by
  induction h generalizing S with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ h ih =>
    obtain ⟨x,hx,hmin⟩ := exists_min_image S cost (card_pos.mp (by omega))
    have hc : b * cost x ≤ W := by
      calc
        _ ≤ S.card * cost x := Nat.mul_le_mul_right _ (by omega)
        _ = ∑ _y ∈ S, cost x := by simp
        _ ≤ ∑ y ∈ S, cost y := sum_le_sum hmin
        _ ≤ W := hw
    have he : b + h ≤ (S.erase x).card := by rw [card_erase_of_mem hx]; omega
    have hr : ∑ y ∈ S.erase x, cost y ≤ W := by
      have hh := add_sum_erase S cost hx
      omega
    obtain ⟨T,ht,hcnt,hsum⟩ := ih (S.erase x) he hr
    have hn : x ∉ T := fun h => notMem_erase _ _ (ht h)
    refine ⟨insert x T,insert_subset hx (ht.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hn,hcnt]
    · rw [sum_insert hn,mul_add,Nat.succ_mul]
      omega

theorem terminal {m h b q loss : ℕ} (hb : 0 < b) (hs : 24*m*h ≤ b)
    (hc : b*loss ≤ m*(h*(12*q))) : 2*loss ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ hb
  have h := Nat.mul_le_mul_right q hs
  nlinarith only [hc,h]

end Nested161

#print axioms Nested161.optimize
#print axioms Nested161.trace_drop
#print axioms Nested161.tiny
#print axioms Nested161.excluded_le
#print axioms Nested161.thin
#print axioms Nested161.all_blue
#print axioms Nested161.short
#print axioms Nested161.room
#print axioms Nested161.witness26
#print axioms Nested161.cheap
#print axioms Nested161.terminal
