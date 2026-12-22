/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Joint upper bounds over consecutive scales
@Nerfvuoefvbuof with Codex

Partial result. The uniformity-three endpoint remains unresolved.
See Bands.md and Matching.md for proofs and qualifications.
-/
import Erdos161Rows

/-! ## The degree at one position -/

open Finset Transfer161 Local161
open scoped Classical

namespace Match161

/-- Deleting a position costs A and removes every omission containing it. -/
lemma degree_bound {n t A s : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F : Pattern t} (hw : 0 < W.card)
    (h : Best W c b (2^s) (2^A) S F) {v : Fin t} (hv : v ∈ S) :
    s * ((S.powersetCard 3 \ F).filter (fun e => v ∈ e)).card ≤ A := by
  let M := S.powersetCard 3 \ F
  let T := S.erase v
  let H := F ∩ T.powersetCard 3
  let D := M.filter fun e => v ∈ e
  let N := T.powersetCard 3 \ H
  have drop : holes T H + D.card ≤ holes S F := by
    have dis : Disjoint N D := by
      refine disjoint_left.mpr fun e he hd => ?_
      have hsub := (mem_powersetCard.mp (mem_sdiff.mp he).1).1
      exact (mem_erase.mp (hsub (mem_filter.mp hd).2)).1 rfl
    have sub : N ∪ D ⊆ M := by
      intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨het,hout⟩ := mem_sdiff.mp he
        obtain ⟨hsub,h3⟩ := mem_powersetCard.mp het
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans (erase_subset _ _),h3⟩,
          fun hf => hout (mem_inter.mpr ⟨hf,het⟩)⟩
      · exact (mem_filter.mp he).1
    change N.card + D.card ≤ M.card
    rw [← card_union_of_disjoint dis]
    exact card_le_card sub
  have hpos : 0 < (keep W c b F).card := by
    have start : W.card ≤ (2^s)^F.card * (keep W c b F).card := by
      simpa [keep] using h.fixed (by positivity) (by positivity) (empty_subset _)
    exact Nat.pos_of_mul_pos_left (hw.trans_le start)
  have more : (keep W c b F).card ≤ (keep W c b H).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,fun e he => hf e (mem_inter.mp he).1⟩
  have compare := h.2 T H inter_subset_right
  have num : (2:ℕ)^(A*T.card+s*holes S F) ≤ 2^(A*S.card+s*holes T H) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      2^(A*T.card+s*holes S F) * (keep W c b F).card =
          (2^A)^T.card * (keep W c b F).card * (2^s)^holes S F := by
            rw [pow_add, pow_mul 2 A, pow_mul 2 s]; ac_rfl
      _ ≤ (2^A)^T.card * (keep W c b H).card * (2^s)^holes S F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ more)
      _ ≤ _ := compare
      _ = 2^(A*S.card+s*holes T H) * (keep W c b F).card := by
        rw [pow_add, pow_mul 2 A, pow_mul 2 s]; ac_rfl
  have exp : A*T.card+s*holes S F ≤ A*S.card+s*holes T H := by
    by_contra! he
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) he).not_ge num
  have sz : S.card = T.card + 1 := by
    unfold T
    rw [card_erase_of_mem hv]
    have := card_pos.mpr ⟨v,hv⟩
    omega
  have costs := Nat.mul_le_mul_left s drop
  rw [mul_add] at costs
  rw [sz, mul_add, mul_one] at exp
  change s * D.card ≤ A
  omega

/-- Above half of the deletion cost the omitted triples form a matching. -/
lemma matching {n t A s : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F : Pattern t} (hw : 0 < W.card)
    (h : Best W c b (2^s) (2^A) S F) (hs : A < 2*s) :
    (↑(S.powersetCard 3 \ F) : Set (Edge t)).Pairwise Disjoint ∧
      3 * holes S F ≤ S.card := by
  let M := S.powersetCard 3 \ F
  have pair : (↑M : Set (Edge t)).Pairwise Disjoint := by
    intro e he f hf hne
    refine disjoint_left.mpr fun v hve hvf => ?_
    have hv := (mem_powersetCard.mp (mem_sdiff.mp he).1).1 hve
    have sub : ({e,f} : Pattern t) ⊆ M.filter (fun u => v ∈ u) :=
      insert_subset (mem_filter.mpr ⟨he,hve⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hf,hvf⟩))
    have two : 2 ≤ (M.filter (fun u => v ∈ u)).card := by
      simpa [hne] using card_le_card sub
    have hbad := (Nat.mul_le_mul_left s two).trans (degree_bound hw h hv)
    exact hs.not_ge ((Nat.mul_comm 2 s).le.trans hbad)
  refine ⟨pair,?_⟩
  have sub : M.biUnion id ⊆ S := by
    intro v hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    exact (mem_powersetCard.mp (mem_sdiff.mp he).1).1 hve
  calc
    3 * holes S F = ∑ _e ∈ M, 3 := by
      rw [sum_const, smul_eq_mul, Nat.mul_comm]
      rfl
    _ = ∑ e ∈ M, e.card := by
      exact sum_congr rfl fun e he => (mem_powersetCard.mp (mem_sdiff.mp he).1).2.symm
    _ = (M.biUnion id).card := by
      rw [card_biUnion (t := id) (fun _ he _ hf hne => pair he hf hne)]
      rfl
    _ ≤ S.card := card_le_card sub

end Match161

/-! ## The bound for one scale -/

open Finset Transfer161 Local161
open scoped Classical

namespace Match161

/-- Count every omitted triple once at each of its three positions and apply
    the deletion inequality at each position. -/
lemma cap {n t A s : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F : Pattern t} (hw : 0 < W.card)
    (h : Best W c b (2^s) (2^A) S F) :
    3*s*holes S F ≤ A*S.card := by
  let M := S.powersetCard 3 \ F
  have sumdeg : (∑ v ∈ S, (M.filter fun e => v ∈ e).card) = 3*holes S F := by
    calc
      _ = ∑ e ∈ M, (S.filter fun v => v ∈ e).card := by
        simp_rw [card_filter]
        rw [sum_comm]
      _ = ∑ _e ∈ M, 3 := by
        refine sum_congr rfl fun e he => ?_
        obtain ⟨hes,h3⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
        have eq : (S.filter fun v => v ∈ e) = e := by
          ext v
          exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hes h,h⟩⟩
        rw [eq,h3]
      _ = _ := by
        rw [sum_const, smul_eq_mul, Nat.mul_comm]
        rfl
  calc
    3*s*holes S F = s * (3*holes S F) := by ac_rfl
    _ = ∑ v ∈ S, s * (M.filter fun e => v ∈ e).card := by rw [← sumdeg, mul_sum]
    _ ≤ ∑ _v ∈ S, A := sum_le_sum fun _ hv => degree_bound hw h hv
    _ = A*S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- The same bound holds for the expected number of local obstructions. -/
lemma cap_q {n t A s : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F : Pattern t} (hw : 0 < W.card)
    (h : Best W c b (2^s) (2^A) S F) :
    3*(s:ℝ)*Rows161.imbalance W c b (2^s) (2^A) S F ≤ A*(S.card:ℝ) := by
  refine (mul_le_mul_of_nonneg_left (Rows161.imbalance_le _ _ _ _ _ _ _)
    (by positivity : 0 ≤ 3*(s:ℝ))).trans ?_
  exact_mod_cast cap hw h

end Match161

/-! ## The projection inequality via finite Hölder -/

open Finset Transfer161 Local161
open scoped Classical

namespace Match161

/-- Equal-exponent Hölder, with a common factor and all data in the naturals. -/
private lemma holder_counts {ι Y : Type} [Fintype Y] (I : Finset ι) (hi : 0 < I.card)
    (a : ℕ) (f : Y → ℕ) (g : ι → Y → ℕ)
    (h : ∀ y, (f y)^I.card ≤ a * ∏ i ∈ I, g i y) :
    (∑ y, f y)^I.card ≤ a * ∏ i ∈ I, ∑ y, g i y := by
  let e := I.equivFin.symm
  have move (u : ι → ℝ) : (∏ i : Fin I.card, u (e i).val) = ∏ i ∈ I, u i := by
    rw [← prod_coe_sort I u]
    exact e.prod_comp (fun i => u i.val)
  let root (x : ℕ) := (x : ℝ) ^ (I.card : ℝ)⁻¹
  have nonneg (x : ℕ) : 0 ≤ root x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have cancel (x : ℕ) : (root x)^I.card = (x : ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hi.ne'
  let d (i : Fin I.card) (y : Y) := root (g (e i).val y)
  have hd (i y) : 0 ≤ d i y := nonneg _
  have point (y : Y) : (f y : ℝ) ≤ root a * ∏ i, d i y := by
    apply le_of_pow_le_pow_left₀ hi.ne'
      (mul_nonneg (nonneg _) (prod_nonneg (fun i _ => hd i y)))
    rw [mul_pow, cancel, ← prod_pow]
    simp only [d, cancel]
    rw [move (fun i => (g i y : ℝ))]
    exact_mod_cast h y
  have hsum : (∑ y, (f y : ℝ)) ≤ root a * ∑ y, ∏ i, d i y := by
    rw [mul_sum]
    exact sum_le_sum (fun y _ => point y)
  have hr : (∑ y, (f y : ℝ))^I.card ≤ (a : ℝ) * ∏ i ∈ I, ∑ y, (g i y : ℝ) := by
    calc
      _ ≤ (root a * ∑ y, ∏ i, d i y)^I.card :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum _
      _ = (a : ℝ) * (∑ y, ∏ i, d i y)^I.card := by rw [mul_pow, cancel]
      _ ≤ (a : ℝ) * ∏ i, ∑ y, (d i y)^I.card :=
        mul_le_mul_of_nonneg_left (Erdos161Holder.finite_holder hi d hd) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [d, cancel]
        rw [move (fun i => ∑ y, (g i y : ℝ))]
  exact_mod_cast hr

variable {n t : ℕ}

/-- Split a family according to its value at i. Every other projection
still records that value, so its cardinality adds over the slices. -/
private lemma slice_sum (X : Family n t) (i j : Fin t) (hij : i ≠ j) :
    (∑ y : Fin n, ((X.filter fun x => x i = y).image (outside ({j} : Edge t))).card) =
      (X.image (outside ({j} : Edge t))).card := by
  let k : {a : Fin t // a ∉ ({j} : Edge t)} := ⟨i,by simpa using hij⟩
  let Z := X.image (outside ({j} : Edge t))
  have eq (y : Fin n) : (X.filter fun x => x i = y).image (outside ({j} : Edge t)) =
      Z.filter (fun z => z k = y) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,hi⟩
    · intro hz
      obtain ⟨hz,hi⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩,rfl⟩
  simp_rw [eq]
  exact (card_eq_sum_card_fiberwise (s := Z) (t := univ)
    (f := fun z => z k) (fun _ _ => mem_univ _)).symm

/-- On each slice the projection dropping the fixed coordinate is injective. -/
private lemma slice_le (X : Family n t) (i : Fin t) (y : Fin n) :
    (X.filter (fun x => x i = y)).card ≤ (X.image (outside ({i} : Edge t))).card := by
  refine card_le_card_of_injOn (outside ({i} : Edge t)) ?_ ?_
  · intro x hx
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
  · intro x hx z hz heq
    funext j
    by_cases h : j = i
    · subst j
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    · exact congrFun heq ⟨j,by simpa using h⟩

/-- The projection inequality for any selected subset of the coordinates. -/
private lemma loom_subset (I : Edge t) (X : Family n t) (hX : 0 < X.card) :
    X.card^I.card ≤ X.card * ∏ i ∈ I, (X.image (outside ({i} : Edge t))).card := by
  induction I using Finset.induction_on generalizing X with
  | empty => simpa using hX
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, prod_insert hi]
    by_cases hz : I.card = 0
    · have hp : 1 ≤ (X.image (outside ({i} : Edge t))).card :=
        card_pos.mpr ((card_pos.mp hX).image _)
      rw [card_eq_zero.mp hz, card_empty, zero_add, pow_one, prod_empty, mul_one]
      exact Nat.le_mul_of_pos_right _ hp
    have hI : 0 < I.card := Nat.pos_of_ne_zero hz
    let Y (y : Fin n) := X.filter fun x => x i = y
    let a := (X.image (outside ({i} : Edge t))).card
    let g (j : Fin t) (y : Fin n) := ((Y y).image (outside ({j} : Edge t))).card
    have bound (y : Fin n) : (Y y).card^I.card ≤ a * ∏ j ∈ I, g j y := by
      by_cases hy : (Y y).card = 0
      · rw [hy, zero_pow hz]
        exact Nat.zero_le _
      exact (ih _ (Nat.pos_of_ne_zero hy)).trans
        (Nat.mul_le_mul_right _ (slice_le X i y))
    have step := holder_counts I hI a (fun y => (Y y).card) g bound
    have hpart : X.card = ∑ y, (Y y).card :=
      card_eq_sum_card_fiberwise (s := X) (t := univ)
        (f := fun x => x i) (fun _ _ => mem_univ _)
    rw [← hpart] at step
    have heq : (∏ j ∈ I, ∑ y, g j y) =
        ∏ j ∈ I, (X.image (outside ({j} : Edge t))).card := by
      refine prod_congr rfl fun j hj => slice_sum X i j ?_
      exact fun h => hi (h ▸ hj)
    rw [heq] at step
    rw [pow_succ', Nat.mul_le_mul_left_iff hX]
    exact step

/-- The discrete Loomis–Whitney inequality for coordinate projections. -/
theorem loom {n t : ℕ} (X : Family n t) (hX : 0 < X.card) :
    X.card^t ≤ X.card * ∏ i : Fin t, (X.image (outside ({i} : Edge t))).card := by
  simpa only [card_univ, Fintype.card_fin] using loom_subset univ X hX

end Match161

/-! ## Replacing a single entry -/

open Finset Transfer161 Local161 Rows161
open scoped Classical

namespace Match161

/-- With constraints involving i dropped, each outside assignment extends
by any value that is not already in use at another position. -/
private lemma extend_outside {n t : ℕ} {c : Col n} {b : Bool}
    {F H : Pattern t} (i : Fin t) (hsub : H ⊆ F) (haway : ∀ e ∈ H, i ∉ e) :
    (n-t+1) * ((keep (tuples n t) c b F).image (outside ({i} : Edge t))).card ≤
      (keep (tuples n t) c b H).card := by
  let X := keep (tuples n t) c b F
  let Y := keep (tuples n t) c b H
  let E : Edge t := {i}
  let P := X.image (outside E)
  let size (u : {j // j ∉ E} → Fin n) := (Y.filter fun y => outside E y = u).card
  have lower (u) (hu : u ∈ P) : n-t+1 ≤ size u := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨ht,hf⟩ := mem_filter.mp hx
    have hinj : Function.Injective x := by
      obtain ⟨f,_,rfl⟩ := mem_image.mp ht
      exact f.injective
    let seen := ((univ : Edge t).erase i).image x
    let free := (univ : Finset (Fin n)) \ seen
    have sz : free.card = n-t+1 := by
      have bound : t ≤ n := by simpa using Fintype.card_le_of_injective x hinj
      have pos := i.isLt
      unfold free seen
      rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hinj,
        card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    let change (a : Fin n) (j : Fin t) := if j = i then a else x j
    rw [← sz]
    refine card_le_card_of_injOn change ?_ ?_
    · intro a ha
      have fresh (j : Fin t) (hj : j ≠ i) : x j ≠ a := by
        intro eq
        exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, eq⟩)
      have inj : Function.Injective (change a) := by
        intro j k he
        by_cases hj : j = i
        · by_cases hk : k = i
          · exact hj.trans hk.symm
          · exact ((fresh k hk) (by simpa [change, hj, hk] using he.symm)).elim
        · by_cases hk : k = i
          · exact ((fresh j hj) (by simpa [change, hj, hk] using he)).elim
          · exact hinj (by simpa [change, hj, hk] using he)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · exact mem_image.mpr ⟨⟨change a, inj⟩, mem_univ _, rfl⟩
      · intro e he
        have same : e.image (change a) = e.image x := by
          apply image_congr
          intro j hj
          exact if_neg (show j ≠ i from fun eq => haway e he (eq ▸ hj))
        unfold OK
        rw [same]
        exact hf e (hsub he)
      · funext j
        exact if_neg (fun eq => j.property (mem_singleton.mpr eq))
    · intro a _ b _ he
      simpa [change] using congrFun he i
  change (n-t+1) * P.card ≤ Y.card
  calc
    _ = ∑ _u ∈ P, (n-t+1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ u ∈ P, size u := sum_le_sum lower
    _ ≤ ∑ u, size u := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = Y.card := (count_by_outside Y E).symm

/-- A projection bound retaining the saving from every omitted triple at i. -/
theorem drop {n t A s : ℕ} {c : Col n} {b : Bool} {S : Edge t} {F : Pattern t}
    (h : Best (tuples n t) c b (2^s) (2^A) S F) (i : Fin t) :
    let X := keep (tuples n t) c b F
    2^(s*((S.powersetCard 3 \ F).filter (fun e => i ∈ e)).card) *
      ((n-t+1)*(X.image (outside ({i} : Edge t))).card) ≤
      2^(if i ∈ S then A else 0) * X.card := by
  intro X
  let M := S.powersetCard 3 \ F
  let T := S.erase i
  let H := F ∩ T.powersetCard 3
  let D := M.filter fun e => i ∈ e
  let N := T.powersetCard 3 \ H
  let Y := keep (tuples n t) c b H
  have saved : holes T H + D.card ≤ holes S F := by
    have dis : Disjoint N D := by
      refine disjoint_left.mpr fun e he hd => ?_
      have hsub := (mem_powersetCard.mp (mem_sdiff.mp he).1).1
      exact (mem_erase.mp (hsub (mem_filter.mp hd).2)).1 rfl
    have sub : N ∪ D ⊆ M := by
      intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨het,hout⟩ := mem_sdiff.mp he
        obtain ⟨hsub,h3⟩ := mem_powersetCard.mp het
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans (erase_subset _ _),h3⟩,
          fun hf => hout (mem_inter.mpr ⟨hf,het⟩)⟩
      · exact (mem_filter.mp he).1
    change N.card + D.card ≤ M.card
    rw [← card_union_of_disjoint dis]
    exact card_le_card sub
  have away : ∀ e ∈ H, i ∉ e := by
    intro e he hi
    exact notMem_erase i S ((mem_powersetCard.mp (mem_inter.mp he).2).1 hi)
  have available : (n-t+1)*(X.image (outside ({i} : Edge t))).card ≤ Y.card :=
    extend_outside i inter_subset_left away
  have cmp : 2^(A*T.card+s*holes S F) * Y.card ≤ 2^(A*S.card+s*holes T H) * X.card := by
    calc
      _ = (2^A)^T.card * Y.card * (2^s)^holes S F := by
        rw [pow_add, pow_mul 2 A, pow_mul 2 s]; ac_rfl
      _ ≤ (2^A)^S.card * X.card * (2^s)^holes T H := h.2 T H inter_subset_right
      _ = _ := by rw [pow_add, pow_mul 2 A, pow_mul 2 s]; ac_rfl
  let z := A*T.card+s*holes T H
  have lo : z+s*D.card ≤ A*T.card+s*holes S F := by
    unfold z
    rw [Nat.add_assoc, ← Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left s saved) _
  have hi : A*S.card+s*holes T H = z+(if i ∈ S then A else 0) := by
    unfold z T
    by_cases hi : i ∈ S
    · have he : S.card = (S.erase i).card + 1 := by
        rw [card_erase_of_mem hi]
        have := card_pos.mpr ⟨i,hi⟩
        omega
      rw [if_pos hi, he, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg hi, erase_eq_of_notMem hi, Nat.add_zero]
  have le := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) lo) available).trans cmp
  rw [hi, pow_add 2 z, pow_add 2 z, Nat.mul_assoc, Nat.mul_assoc] at le
  exact Nat.le_of_mul_le_mul_left le (by positivity)

end Match161

/-! ## Multiplying the projection bounds -/

open Finset Transfer161 Local161 Rows161
open scoped Classical

namespace Match161

/-- Multiply the one-position inequalities. Here the projection
    estimate converts the product into a bound on the whole family. -/
lemma project_bound {n t A s : ℕ} (S : Edge t) (F : Pattern t)
    (X : Family n t) (hp : 0 < X.card)
    (hl : X.card^t ≤ X.card * ∏ i : Fin t, (X.image (outside ({i} : Edge t))).card)
    (hd : ∀ i : Fin t, 2^(s*((S.powersetCard 3 \ F).filter (fun e => i ∈ e)).card) *
      ((n-t+1)*(X.image (outside ({i} : Edge t))).card) ≤
      2^(if i ∈ S then A else 0) * X.card) :
    2^(3*(s*holes S F)) * (n-t+1)^t ≤ 2^(A*S.card) * X.card := by
  let M := S.powersetCard 3 \ F
  have sumdeg : (∑ i : Fin t, s*(M.filter fun e => i ∈ e).card) = 3*(s*holes S F) := by
    rw [← mul_sum]
    have eq : (∑ i : Fin t, (M.filter fun e => i ∈ e).card) = holes S F * 3 := by
      calc
        _ = ∑ e ∈ M, ((univ : Edge t).filter fun i => i ∈ e).card := by
          simp_rw [card_filter]
          rw [sum_comm]
        _ = ∑ _e ∈ M, 3 := by
          refine sum_congr rfl fun e he => ?_
          simpa using (mem_powersetCard.mp (mem_sdiff.mp he).1).2
        _ = _ := by rw [sum_const, smul_eq_mul]; rfl
    rw [eq]
    ring
  have sumA : (∑ i : Fin t, if i ∈ S then A else 0) = A*S.card := by
    rw [sum_ite_mem,univ_inter,sum_const, smul_eq_mul,Nat.mul_comm]
  have hprod := Finset.prod_le_prod' (s := univ) (fun i _ => hd i)
  rw [prod_mul_distrib,prod_mul_distrib, prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
  rw [sumdeg,sumA,prod_const,prod_const,card_univ,Fintype.card_fin] at hprod
  let Z := ∏ i : Fin t, (X.image (outside ({i} : Edge t))).card
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < X.card^t)
  calc
    _ ≤ 2^(3*(s*holes S F)) * (n-t+1)^t * (X.card * Z) := Nat.mul_le_mul_left _ hl
    _ = 2^(3*(s*holes S F)) * ((n-t+1)^t * Z) * X.card := by ring
    _ ≤ (2^(A*S.card) * X.card^t) * X.card := Nat.mul_le_mul_right _ hprod
    _ = _ := by ring

end Match161

/-! ## Counting without replacement -/

open Finset Rows161

namespace Match161

/-- The number of injections is within a factor of two of the product
    of the smallest number of choices at each step. -/
lemma workspace {n t : ℕ} (ht : 0 < t) (hn : 2*t^2 ≤ n) :
    (tuples n t).card ≤ 2*(n-t+1)^t := by
  have ht2 : t ≤ t^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ ht
  have hnpos : 0 < n := by omega
  let a := n-t+1
  have ha : a ≤ n := by unfold a; omega
  have hpart : n ≤ a + t := by unfold a; omega
  have bound (k : ℕ) : n*n^k ≤ n*a^k + k*t*n^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have extra : n*t*a^k ≤ t*n^(k+1) := by
        rw [pow_succ]
        exact (Nat.mul_le_mul_left (n*t) (Nat.pow_le_pow_left ha k)).trans_eq (by ring)
      calc
        n*n^(k+1) = (n*n^k)*n := by ring
        _ ≤ (n*a^k + k*t*n^k)*n := Nat.mul_le_mul_right _ ih
        _ = n*a^k*n + k*t*n^(k+1) := by ring
        _ ≤ n*a^k*(a+t) + k*t*n^(k+1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpart) le_rfl
        _ = n*a^(k+1) + n*t*a^k + k*t*n^(k+1) := by ring
        _ ≤ n*a^(k+1) + t*n^(k+1) + k*t*n^(k+1) := by gcongr
        _ = n*a^(k+1) + (k+1)*t*n^(k+1) := by ring
  have full : (tuples n t).card ≤ n^t := by
    have h := card_le_univ (tuples n t)
    simpa [Transfer161.Ω, Fintype.card_fun] using h
  apply full.trans
  apply Nat.le_of_mul_le_mul_left _ hnpos
  have room : 2*(t*t*n^t) ≤ n*n^t := by
    rw [← Nat.mul_assoc, ← sq]
    exact Nat.mul_le_mul_right _ hn
  change n*n^t ≤ n*(2*a^t)
  rw [mul_left_comm n 2]
  have key := bound t
  omega

end Match161

/-! ## Paying for past scales at each optimum -/

open Finset Transfer161 Local161 Rows161
open scoped Classical
namespace Match161

/-- The mass at an optimum is nonzero. -/
lemma mass_pos {n t R B : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F : Pattern t}
    (hw : 0 < W.card) (hb : 0 < B) (p : Best W c b B R S F) :
    0 < (keep W c b F).card := by
  have he : keep W c b ∅ = W := by simp [keep]
  have h := p.2 ∅ ∅ (empty_subset _)
  rw [he,card_empty,pow_zero,one_mul] at h
  by_contra! hn
  rw [show (keep W c b F).card = 0 by omega,mul_zero,zero_mul] at h
  exact (by positivity : 0 < W.card * B^holes S F).not_ge h

/-- Clear the denominators in the telescoping cost comparison on a
    consecutive interval of scales. M is the unpenalized mass,
    v the current scale times the number of omissions. -/
lemma pay {k : ℕ} (M v : ℕ → ℕ) (D : ℕ)
    (start : M 0 ≤ D)
    (step : ∀ i, i < k → M (i+1)^2 * 2^(2*v i) ≤ M i^2 * 2^(v (i+1))) :
    ∀ i, i ≤ k →
      2^(v 0 + ∑ j ∈ range (i+1), v j) * M i^2 ≤ D^2 * 2^(2*v i) := by
  intro i hi
  induction i with
  | zero =>
    simp only [zero_add, sum_range_one, ← two_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left start _)
  | succ i ih =>
    let z := v 0 + ∑ j ∈ range (i+1), v j
    rw [sum_range_succ, ← add_assoc, pow_add]
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*v i))
    calc
      _ = 2^z * 2^(v (i+1)) * (M (i+1)^2 * 2^(2*v i)) := by unfold z; ring
      _ ≤ 2^z * 2^(v (i+1)) * (M i^2 * 2^(v (i+1))) := Nat.mul_le_mul_left _ (step i hi)
      _ = (2^z * M i^2) * 2^(2*v (i+1)) := by rw [two_mul, pow_add (2 : ℕ) (v (i+1))]; ring
      _ ≤ D^2 * 2^(2*v i) * 2^(2*v (i+1)) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by ac_rfl

lemma combine_cost {v P Z M U : ℕ} (hZ : 0 < Z)
    (hc : 2^P * M^2 ≤ (2^U * Z)^2 * 2^(2*v))
    (hm : 2^(3*v) * Z ≤ M) : P + 4*v ≤ 2*U := by
  have hh : 2^(P + 4*v) * (2^(2*v) * Z^2) ≤ 2^(2*U) * (2^(2*v) * Z^2) := by
    calc
      _ = 2^P * (2^(3*v) * Z)^2 := by
        rw [mul_pow, ← pow_mul, pow_add, ← mul_assoc, mul_assoc (2^P), ← pow_add,
          show 4*v + 2*v = 3*v*2 by omega, mul_assoc]
      _ ≤ 2^P * M^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
      _ ≤ _ := hc
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm U 2]; ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hh (by positivity))

lemma monotone_price {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (ha : v * 2^a ≤ u * 2^b) (hb : u * 2^(2*b) ≤ v * 2^(2*a)) : b ≤ a := by
  have hp : u*v * 2^(a+2*b) ≤ u*v * 2^(b+2*a) := by
    rw [pow_add,pow_add]
    calc
      _ = (v * 2^a) * (u * 2^(2*b)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul ha hb
      _ = _ := by ac_rfl
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_left hp (by positivity))
  omega

end Match161

/-! ## The numerical bound on a consecutive interval -/

open Finset
open scoped Classical

namespace Match161

/-- Candidate constant at breakpoint j in a window of length k+1. -/
noncomputable def windowConstant (k j : ℕ) : ℝ :=
  2 - 1 / (3 * 2^j) - 4/3 * (4/5)^(k-j)

/-- The two affine upper bounds for P imply a bound at one of the
    breakpoints. The first bound controls growth up to the breakpoint
    and the second controls the remaining tail. -/
private lemma window_affine {k : ℕ} {P : ℕ → ℝ} {x U : ℝ}
    (hx : 3*x ≤ U)
    (hg : ∀ i, i ≤ k → P i ≤ 2^i * x)
    (hp : ∀ i, i < k → P (i+1) ≤ (4/5) * P i + U/5) :
    ∃ j ≤ k, 2 * P k - x ≤ windowConstant k j * U := by
  let I := (range (k+1)).filter fun i => 3 * 2^i * x ≤ U
  have nz : I.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using hx⟩⟩
  let j := I.max' nz
  obtain ⟨hjk,hj⟩ := mem_filter.mp (I.max'_mem nz)
  have jk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hjk)
  change 3 * (2:ℝ)^j * x ≤ U at hj
  have tail (l : ℕ) (hl : j+l ≤ k) :
      P (j+l) ≤ U - (4/5)^l * (U - P j) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have prev := ih (by omega)
      have next := hp (j+l) (by omega)
      rw [pow_succ]
      change P (j+l+1) ≤ _
      linarith
  have bound : 2 * P k - x ≤ 2 * (U - (4/5)^(k-j) * (U - 2^j*x)) - x := by
    have last := tail (k-j) (by omega)
    rw [Nat.add_sub_of_le jk] at last
    have prod := mul_le_mul_of_nonneg_left (hg j jk) (by positivity : (0:ℝ) ≤ (4/5)^(k-j))
    linarith
  by_cases slope : 1 ≤ 2 * (4/5:ℝ)^(k-j) * 2^j
  · refine ⟨j,jk,bound.trans ?_⟩
    have xu : x ≤ U / (3*2^j) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have nonneg := mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr xu)
    unfold windowConstant
    rw [div_eq_mul_inv U] at nonneg
    rw [div_eq_mul_inv (1:ℝ)]
    have eq : (2:ℝ)^j * (3 * 2^j)⁻¹ = 1/3 := by field_simp
    have shift := congrArg (fun z : ℝ => 2 * (4/5)^(k-j) * U * z) eq
    linarith
  · have lt : j < k := by
      by_contra! hge
      rw [Nat.sub_eq_zero_of_le hge, pow_zero] at slope
      have pos : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      linarith
    have lower : U / (3*2^(j+1)) ≤ x := by
      apply (div_le_iff₀ (by positivity)).mpr
      by_contra! small
      have mem : j+1 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),by linarith⟩
      have impossible : j+1 ≤ j := le_max' I _ mem
      omega
    refine ⟨j+1,lt,bound.trans ?_⟩
    have nonneg := mul_nonneg (sub_nonneg.mpr (not_le.mp slope).le) (sub_nonneg.mpr lower)
    unfold windowConstant
    rw [div_eq_mul_inv U] at nonneg
    rw [div_eq_mul_inv (1:ℝ)]
    have eq : (2:ℝ)^j * (3 * 2^(j+1))⁻¹ = 1/6 := by rw [pow_succ]; field_simp; ring
    have shift := congrArg (fun z : ℝ => 2 * (4/5)^(k-j) * U * z) eq
    have p : (4/5:ℝ)^(k-j) = (4/5)^(k-(j+1)) * (4/5) := by
      rw [show k-j = k-(j+1)+1 by omega, pow_succ]
    rw [p] at nonneg shift ⊢
    linarith

/-- For consecutive dyadic scales, v i is the scale times the number of
    omissions. The first hypothesis is the cumulative cost plus the
    degree penalty after clearing a factor of two. -/
lemma window {k : ℕ} {v : ℕ → ℝ} {U : ℝ}
    (h : ∀ i, i ≤ k → v 0 + (∑ j ∈ range (i+1), v j) + 4 * v i ≤ 2*U)
    (hg : ∀ i, i < k → v (i+1) ≤ 2 * v i) :
    ∃ j ≤ k, (∑ i ∈ range (k+1), v i) ≤ windowConstant k j * U := by
  let P (i : ℕ) := (v 0 + ∑ j ∈ range (i+1), v j) / 2
  have base : P 0 = v 0 := by simp [P]
  have recP (i : ℕ) : P (i+1) = P i + v (i+1)/2 := by
    unfold P
    rw [sum_range_succ]
    ring
  have capP (i : ℕ) (hi : i ≤ k) : P i + 2 * v i ≤ U := by
    unfold P
    linarith [h i hi]
  have growth (i : ℕ) (hi : i ≤ k) : P i ≤ 2^i * v 0 ∧ v i ≤ 2^i * v 0 := by
    induction i with
    | zero => simp [base]
    | succ i ih =>
      obtain ⟨hp,hv⟩ := ih (by omega)
      have next := hg i hi
      rw [recP,pow_succ]
      constructor <;> linarith
  have step (i : ℕ) (hi : i < k) : P (i+1) ≤ 4/5 * P i + U/5 := by
    linarith [capP (i+1) hi, recP i]
  have start : 3 * v 0 ≤ U := by linarith [capP 0 (Nat.zero_le _), base]
  obtain ⟨j,hj,hm⟩ := window_affine start (fun i hi => (growth i hi).1) step
  refine ⟨j,hj,?_⟩
  unfold P at hm
  linarith

end Match161

/-! ## The cumulative estimate for arbitrary colorings -/

open Finset Transfer161 Local161 Rows161
open scoped Classical
namespace Match161

/-- A joint bound on consecutive scales, uniform in the initial scale,
    the triple coloring, the color and all maximizing choices. -/
theorem band {n t k A u : ℕ} (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (c : Col n) (b : Bool) (S : ℕ → Edge t) (F : ℕ → Pattern t)
    (best : ∀ i, i ≤ k → Best (tuples n t) c b (2^(u*2^i)) (2^A) (S i) (F i)) :
    ∃ j ≤ k, (∑ i ∈ range (k+1), (↑(u*2^i:ℕ) : ℝ) *
      imbalance (tuples n t) c b (2^(u*2^i)) (2^A) (S i) (F i)) ≤
      windowConstant k j * (↑(A*t+1:ℕ) : ℝ) := by
  let W := tuples n t
  let s := fun i : ℕ => u * 2^i
  let m := fun i => holes (S i) (F i)
  let v := fun i => s i * m i
  let X := fun i => keep W c b (F i)
  let M := fun i => 2^(A*(S i).card) * (X i).card
  let Z := (n-t+1)^t
  have ht' : t ≤ n := by nlinarith
  have hw : 0 < W.card := by
    unfold W
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using ht'))
  have hX (i : ℕ) (hi : i ≤ k) : 0 < (X i).card :=
    mass_pos hw (by positivity) (best i hi)
  have hM (i : ℕ) (hi : i ≤ k) : 0 < M i :=
    Nat.mul_pos (by positivity) (hX i hi)
  have hs (i : ℕ) : s (i+1) = 2 * s i := by unfold s; rw [pow_succ]; ring
  have compare (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
      M j * 2^(s i * m i) ≤ M i * 2^(s i * m j) := by
    have h := (best i hi).2 _ _ (best j hj).1
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h
  have start : M 0 ≤ 2^(A*t+1) * Z := by
    have sz : (S 0).card ≤ t := by simpa using card_le_univ (S 0)
    rw [pow_add,pow_one, mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A sz))
      ((card_filter_le ..).trans (workspace ht hn))
  have step (i : ℕ) (hi : i < k) : M (i+1)^2 * 2^(2*v i) ≤ M i^2 * 2^(v (i+1)) := by
    have h := Nat.pow_le_pow_left (compare i (i+1) hi.le hi) 2
    rw [mul_pow (M (i+1)) (2^(s i * m i)),mul_pow (M i) (2^(s i * m (i+1))),
      ← pow_mul (2:ℕ) (s i * m i) 2, ← pow_mul (2:ℕ) (s i * m (i+1)) 2] at h
    unfold v
    rw [hs, mul_assoc 2 (s i) (m (i+1)), mul_comm 2 (s i*m i),
      mul_comm 2 (s i*m (i+1))]
    exact h
  have costs (i : ℕ) (hi : i ≤ k) :
      (v 0 + (∑ j ∈ range (i+1), v j) + 4 * v i) ≤ 2*(A*t+1) := by
    have mass : 2^(3*v i) * Z ≤ M i :=
      project_bound (S i) (F i) (X i) (hX i hi) (loom _ (hX i hi)) (drop (best i hi))
    exact combine_cost (by unfold Z; positivity) (pay M v _ start step i hi) mass
  have growth (i : ℕ) (hi : i < k) : v (i+1) ≤ 2*v i := by
    have h := compare (i+1) i hi hi.le
    rw [hs,mul_assoc 2 (s i) (m (i+1)),mul_assoc 2 (s i) (m i)] at h
    have h' := monotone_price (hM i hi.le) (hM (i+1) hi)
      (compare i (i+1) hi.le hi) h
    unfold v
    rw [hs,mul_assoc]
    exact Nat.mul_le_mul_left _ h'
  obtain ⟨j,hj,bound⟩ := window (k := k) (v := fun i => (v i : ℝ)) (U := (↑(A*t+1:ℕ) : ℝ))
    (fun i hi => by exact_mod_cast costs i hi) (fun i hi => by exact_mod_cast growth i hi)
  refine ⟨j,hj,le_trans ?_ bound⟩
  apply sum_le_sum
  intro i _
  unfold v
  rw [Nat.cast_mul (s i)]
  exact mul_le_mul_of_nonneg_left (imbalance_le ..) (by positivity)

end Match161

#print axioms Match161.degree_bound
#print axioms Match161.matching
#print axioms Match161.cap_q
#print axioms Match161.loom
#print axioms Match161.project_bound
#print axioms Match161.window
#print axioms Match161.band
