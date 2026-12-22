/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | A fixed budget at nearby tuple sizes
@Nerfvuoefvbuof with Codex

Partial result. See Sizes.md for the remaining quantifier.
-/
import Erdos161Separation

open Finset Transfer161 Local161 Rows161 Match161 Twin161
open scoped Classical
namespace Size161

variable {n t A s r l : ℕ} {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}

/-- Work in t slots with at most r active. Other slots are dummy coordinates. -/
def Opt (n t r A s : ℕ) (c : Col n) (b : Bool) (S : Edge t) (F : Pattern t) : Prop :=
  F ⊆ S.powersetCard 3 ∧ S.card ≤ r ∧ ∀ T : Edge t, ∀ H : Pattern t,
    T.card ≤ r → H ⊆ T.powersetCard 3 →
    (2^A)^T.card * (keep (tuples n t) c b H).card * (2^s)^holes S F ≤
      (2^A)^S.card * (keep (tuples n t) c b F).card * (2^s)^holes T H

lemma original :
    Opt n t t A s c b S F ↔ Best (tuples n t) c b (2^s) (2^A) S F := by
  have sz (T : Edge t) : T.card ≤ t := by simpa using card_le_univ T
  exact ⟨fun h => ⟨h.1,fun T H => h.2.2 T H (sz T)⟩,
    fun h => ⟨h.1,sz S,fun T H _ => h.2 T H⟩⟩

/- Adapt the deletion argument in Erdos161Bands to an active cap. -/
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
theorem drop_cap {n t A s r : ℕ} {c : Col n} {b : Bool} {S : Edge t} {F : Pattern t}
    (h : Opt n t r A s c b S F) (i : Fin t) :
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
      _ ≤ (2^A)^S.card * X.card * (2^s)^holes T H := h.2.2 T H ((card_le_card (erase_subset _ _)).trans h.2.1) inter_subset_right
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


/-- The integer logarithm of the weighted survivor count with common
    denominator (n-t+1)^t. -/
def Bits (n t A : ℕ) (c : Col n) (b : Bool) (S : Edge t) (F : Pattern t) (w : ℕ) : Prop :=
  2^w * (n-t+1)^t ≤ 2^(A*S.card)*(keep (tuples n t) c b F).card ∧
  2^(A*S.card)*(keep (tuples n t) c b F).card < 2^(w+1)*(n-t+1)^t

lemma bits (ht : 0 < t) (hn : 2*t^2 ≤ n) (p : Opt n t r A s c b S F) :
    ∃ w, Bits n t A c b S F w ∧ 3*(s*holes S F) ≤ w ∧ w ≤ A*r+1 := by
  let W := tuples n t
  let Z := (n-t+1)^t
  let X := keep W c b F
  let M := 2^(A*S.card)*X.card
  have hz : 0 < Z := by unfold Z; positivity
  have htn : t ≤ n := by nlinarith
  have hw : 0 < W.card := by
    unfold W
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  have hx : 0 < X.card := by
    have he : keep W c b ∅ = W := by simp [keep]
    have hh := p.2.2 ∅ ∅ (by simp) (empty_subset _)
    change (2^A)^(∅ : Edge t).card * (keep W c b ∅).card * _ ≤ (2^A)^S.card*X.card*_ at hh
    rw [he] at hh
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero, zero_mul] at hh
    exact (by positivity : 0 < (2^A)^(∅ : Edge t).card * W.card * (2^s)^holes S F).not_ge hh
  have low : 2^(3*(s*holes S F))*Z ≤ M :=
    project_bound S F X hx (loom _ hx) (drop_cap p)
  have up : M ≤ 2^(A*r+1)*Z := by
    unfold M
    rw [pow_add, pow_one, mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A p.2.1))
      ((card_filter_le ..).trans (workspace ht hn))
  let w := Nat.log 2 (M/Z)
  have hdiv : 2^(3*(s*holes S F)) ≤ M/Z := (Nat.le_div_iff_mul_le hz).mpr low
  have hw₁ : 2^w * Z ≤ M := (Nat.le_div_iff_mul_le hz).mp
    (Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (by positivity) hdiv)))
  have hw₂ : M < 2^(w+1) * Z := (Nat.div_lt_iff_lt_mul hz).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  refine ⟨w,⟨hw₁,hw₂⟩,?_,?_⟩
  · have := Nat.lt_of_mul_lt_mul_right (low.trans_lt hw₂)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this)
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right (hw₁.trans up) hz)

lemma compare_bits {w u : ℕ} (p : Opt n t r A s c b S F)
    (hw : Bits n t A c b S F w)
    (hu : 2^u*(n-t+1)^t ≤ 2^(A*S'.card)*(keep (tuples n t) c b F').card)
    (hs : S'.card ≤ r) (hf : F' ⊆ S'.powersetCard 3) :
    u + s*holes S F ≤ w + s*holes S' F' := by
  let Z := (n-t+1)^t
  have step := p.2.2 S' F' hs hf
  simp only [← pow_mul] at step
  have he : 2^(u+s*holes S F)*Z < 2^((w+s*holes S' F')+1)*Z := by
    rw [show w+s*holes S' F'+1 = w+1+s*holes S' F' by omega, pow_add 2 u,
      pow_add 2 (w+1), mul_right_comm _ _ Z, mul_right_comm _ (2^(s*holes S' F')) Z]
    exact (Nat.mul_le_mul_right _ hu).trans_lt
      (step.trans_lt (Nat.mul_lt_mul_of_pos_right hw.2 (by positivity)))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right he))

private lemma emp (H : Pattern t) : holes ∅ H = 0 := by
  unfold holes
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨hsub,h3⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
  have := card_le_card hsub
  simp [h3] at this

lemma peel (hs : S.card ≤ r+1) (hf : F ⊆ S.powersetCard 3) :
    ∃ U : Edge t, ∃ H : Pattern t, H ⊆ F ∧ H ⊆ U.powersetCard 3 ∧ U.card ≤ r ∧
      S.card ≤ U.card+1 ∧ (r+1)^3 * holes U H ≤ r^3 * holes S F := by
  by_cases hz : S.Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.mp hz
    subst S
    exact ⟨∅,F,Subset.rfl,hf,by simp,by simp,by simp [emp]⟩
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (deg S F) hz
  have hg : 3*holes S F ≤ (r+1)*deg S F i := by
    rw [← sum_degrees S F]
    calc
      _ ≤ ∑ _j ∈ S, deg S F i := sum_le_sum hmax
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
  let M := S.powersetCard 3 \ F
  let T := S.erase i
  let H := F ∩ T.powersetCard 3
  let D := M.filter fun e => i ∈ e
  let N := T.powersetCard 3 \ H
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
  have hc : S.card = T.card + 1 := by
    unfold T
    rw [card_erase_of_mem hi]
    have : 0 < S.card := card_pos.mpr hz
    omega
  refine ⟨T,H,inter_subset_left,inter_subset_right,by omega,by omega,?_⟩
  change 3*holes S F ≤ (r+1)*D.card at hg
  have hh : (r+1)*holes T H + 3*holes S F ≤ (r+1)*holes S F := by
    have z := Nat.mul_le_mul_left (r+1) saved
    rw [Nat.mul_add] at z
    omega
  nlinarith only [Nat.mul_le_mul_left ((r+1)^2) hh, Nat.zero_le (r*holes S F),
    Nat.zero_le (holes S F)]

lemma shrink (hl : l ≤ r) (hs : S.card ≤ r) (hf : F ⊆ S.powersetCard 3) :
    ∃ U : Edge t, ∃ H : Pattern t, H ⊆ F ∧ H ⊆ U.powersetCard 3 ∧ U.card ≤ l ∧
      l + S.card ≤ r + U.card ∧ r^3 * holes U H ≤ l^3 * holes S F := by
  induction r, hl using Nat.le_induction generalizing S F with
  | base => exact ⟨S,F,Subset.rfl,hf,hs,le_rfl,le_rfl⟩
  | succ r hl ih =>
    obtain ⟨V,G,hg,hv,hr,hcard,hcost⟩ := peel hs hf
    obtain ⟨U,H,hH,hu,hl',hc,he⟩ := ih hr hv
    refine ⟨U,H,hH.trans hg,hu,hl',by omega,?_⟩
    by_cases h0 : r = 0
    · have := Nat.eq_zero_of_le_zero (show U.card ≤ 0 by omega)
      rw [card_eq_zero.mp this]
      simp [emp]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r^3 by positivity)
    calc
      _ = (r+1)^3 * (r^3 * holes U H) := by ring
      _ ≤ (r+1)^3 * (l^3 * holes V G) := Nat.mul_le_mul_left _ he
      _ = l^3 * ((r+1)^3 * holes V G) := by ring
      _ ≤ l^3 * (r^3 * holes S F) := Nat.mul_le_mul_left _ hcost
      _ = _ := by ring

lemma down_bits {w : ℕ} {U : Edge t} {H : Pattern t}
    (hw : Bits n t A c b S F w) (hH : H ⊆ F) (hcard : l+S.card ≤ r+U.card)
    (he : A*r ≤ w+A*l) :
    2^(w+A*l-A*r)*(n-t+1)^t ≤ 2^(A*U.card)*(keep (tuples n t) c b H).card := by
  have inc : keep (tuples n t) c b F ⊆ keep (tuples n t) c b H := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,fun e he => h e (hH he)⟩
  have hh : A*l + A*S.card ≤ A*r + A*U.card := by
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left A hcard
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(A*r) by positivity)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le he, Nat.add_comm w, pow_add, mul_assoc]
  refine (Nat.mul_le_mul_left _ hw.1).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hh) (card_le_card inc)

private lemma arith_down {x y z w : ℕ} (size : 10000 ≤ A*r) (lo : 9*r ≤ 10*l)
    (hi : l ≤ r) (p : 59*(A*r) < 100*(x+2*y)) (q : 19*(A*l) < 60*z+40)
    (budget : x+5*y ≤ w) (cap : 3*x ≤ w)
    (sh : 400*r*(w+z) ≤ 400*r*(A*r+1) + 361*l*x) : False := by
  have hr : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this] at size
  have bound : 59*(A*r) ≤ 60*w := by omega
  have f : 361*l ≤ 1200*r := by omega
  have gate := Nat.mul_le_mul_left (1200*r - 361*l) bound
  rw [Nat.sub_mul, Nat.sub_mul] at gate
  have rg := Nat.mul_le_mul_right (59*(A*r)) f
  have wg := Nat.mul_le_mul_right (60*w) f
  have g : 1200*r*(59*(A*r)) + 361*l*(60*w) ≤
      1200*r*(60*w) + 361*l*(59*(A*r)) := by omega
  linarith only [g, sh, Nat.mul_le_mul_left l cap, Nat.mul_lt_mul_of_pos_left q hr,
    Nat.mul_le_mul_left (A*r) lo, Nat.mul_le_mul_left r size, hr]

private lemma hole_ratio {x y : ℕ} (hr : 0 < r) (hi : 20*l ≤ 19*r)
    (h : r^3 * y ≤ l^3 * x) : 400*r*y ≤ 361*l*x := by
  have h₂ := Nat.pow_le_pow_left hi 2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  linarith only [h, Nat.mul_le_mul_right (l*x) h₂]

/-- The first price in a violation has a large omission count. -/
lemma certificate (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (p : Opt n t r A s c b S F) (q : Opt n t r A (2*s) c b S' F')
    (h : 59*(A*r) < 100*(s*holes S F + 2*(s*holes S' F'))) :
    ∃ w w', Bits n t A c b S F w ∧ Bits n t A c b S' F' w' ∧
    3*(s*holes S F) ≤ w ∧ w ≤ A*r+1 ∧ s*holes S F + 5*(s*holes S' F') ≤ w ∧
    19*(A*r) < 60*(s*holes S F)+40 ∧ w' + s*holes S F ≤ w + s*holes S' F' := by
  obtain ⟨w,hw,hx,hU⟩ := bits ht hn p
  obtain ⟨u,hu,hy,_⟩ := bits ht hn q
  have cp := compare_bits p hw hu.1 q.2.1 q.1
  rw [Nat.mul_assoc 2] at hy
  exact ⟨w,u,hw,hu,hx,hU,by omega,by omega,cp⟩

theorem separated_sizes {v : ℕ} {V V' : Edge t} {G G' : Pattern t}
    (ht : 0 < t) (hn : 2*t^2 ≤ n) (size : 10000 ≤ A*r)
    (lo : 9*r ≤ 10*l) (hi : 20*l ≤ 19*r) (dv : v ≤ s ∨ 2*s ≤ v)
    (p : Opt n t r A s c b S F) (q : Opt n t r A (2*s) c b S' F')
    (p' : Opt n t l A v c b V G) (q' : Opt n t l A (2*v) c b V' G') :
    100*(s*holes S F + 2*(s*holes S' F')) ≤ 59*(A*r) ∨
    100*(v*holes V G + 2*(v*holes V' G')) ≤ 59*(A*l) := by
  by_contra! bad
  obtain ⟨w,w',hw,hw',wx,wu,wy,_,cp⟩ := certificate ht hn p q bad.1
  obtain ⟨u,_,hu,_,uz,uu,_,z,_⟩ := certificate ht hn p' q' bad.2
  have low : 9*(A*r) ≤ 10*(A*l) := by
    linarith only [Nat.mul_le_mul_left A lo]
  have hl : l ≤ r := by omega
  have h₁ := bad.1
  rcases dv with dv | dv
  · obtain ⟨U,H,hH,hf,hs,hc,he⟩ := shrink hl p.2.1 p.1
    have hr : 0 < r := by
      by_contra! h
      have : r = 0 := by omega
      simp [this] at size
    have shift : A*r ≤ w+A*l := by omega
    have bound := compare_bits p' hu (down_bits hw hH hc shift) hs hf
    have hh : w+v*holes V G ≤ A*r+1+v*holes U H := by omega
    have step : 400*r*(v*holes U H) ≤ 361*l*(s*holes S F) := by
      have tmp := Nat.mul_le_mul_left v (hole_ratio hr hi he)
      have tmp' := Nat.mul_le_mul_left (361*l*holes S F) dv
      linarith only [tmp,tmp']
    apply arith_down size lo hl h₁ z wy wx
    linarith only [Nat.mul_le_mul_left (400*r) hh, step]
  · have lim := compare_bits q hw' hu.1 (p'.2.1.trans hl) p'.1
    have step := Nat.mul_le_mul_right (holes V G) dv
    simp only [Nat.mul_assoc 2] at lim step
    omega

theorem exists_opt (n t r A s : ℕ) (c : Col n) (b : Bool) :
    ∃ S F, Opt n t r A s c b S F := by
  let P := univ.filter fun p : Edge t × Pattern t =>
    p.2 ⊆ p.1.powersetCard 3 ∧ p.1.card ≤ r
  have hP : P.Nonempty := ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,empty_subset _,by simp⟩⟩
  let score (p : Edge t × Pattern t) : ℚ :=
    (↑((2^A)^p.1.card * (keep (tuples n t) c b p.2).card : ℕ) : ℚ) /
      ↑((2^s)^holes p.1 p.2 : ℕ)
  obtain ⟨⟨S,F⟩,hf,hm⟩ := P.exists_max_image score hP
  refine ⟨S,F,(mem_filter.mp hf).2.1,(mem_filter.mp hf).2.2,fun T H hr h => ?_⟩
  have hq := hm (T,H) (mem_filter.mpr ⟨mem_univ _,h,hr⟩)
  unfold score at hq
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hq
  exact_mod_cast hq

def Safe (n t r A u : ℕ) (c : Col n) (b : Bool) : Prop :=
  ∀ (i : ℕ) (S S' : Edge t) (F F' : Pattern t),
    let s := u*2^i
    Opt n t r A s c b S F → Opt n t r A (2*s) c b S' F' →
    100*(s*holes S F + 2*(s*holes S' F')) ≤ 59*(A*r)

lemma two_sizes (ht : 0 < t) (hn : 2*t^2 ≤ n) (size : 10000 ≤ A*r)
    (lo : 9*r ≤ 10*l) (hi : 20*l ≤ 19*r) (u : ℕ) (c : Col n) (b : Bool) :
    Safe n t r A u c b ∨ Safe n t l A u c b := by
  by_contra! h
  unfold Safe at h
  dsimp at h
  push Not at h
  obtain ⟨⟨i,S,T,F,H,p,q,h₁⟩,⟨j,V,W,G,K,p',q',h₂⟩⟩ := h
  have dv : u*2^j ≤ u*2^i ∨ 2*(u*2^i) ≤ u*2^j := by
    rcases le_or_gt j i with he | he
    · exact Or.inl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))
    · right
      rw [show 2*(u*2^i) = u*2^(i+1) by rw [pow_succ]; ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
  exact h₂.not_ge ((separated_sizes ht hn size lo hi dv p q p' q').resolve_left h₁.not_ge)

private lemma pick_bool {p q r : Bool → Prop} (pq : ∀ b, p b ∨ q b)
    (pr : ∀ b, p b ∨ r b) (qr : ∀ b, q b ∨ r b) :
    (∀ b, p b) ∨ (∀ b, q b) ∨ (∀ b, r b) := by
  simp only [Bool.forall_bool] at *
  tauto

theorem three_sizes {m : ℕ} (hm : 0 < m) (hn : 2*(20*m)^2 ≤ n)
    (size : 10000 ≤ A*(19*m)) (u : ℕ) (c : Col n) :
    ∃ l ∈ ({20*m,19*m,18*m} : Finset ℕ), ∀ b, Safe n (20*m) l A u c b := by
  have ht : 0 < 20*m := by positivity
  have sz : 10000 ≤ A*(20*m) := size.trans (Nat.mul_le_mul_left A (by omega))
  have pq := two_sizes (r := 20*m) (l := 19*m) ht hn sz (by omega) (by omega) u c
  have pr := two_sizes (r := 20*m) (l := 18*m) ht hn sz (by omega) (by omega) u c
  have qr := two_sizes (r := 19*m) (l := 18*m) ht hn size (by omega) (by omega) u c
  rcases pick_bool pq pr qr with h | h | h
  · exact ⟨20*m, by simp,h⟩
  · exact ⟨19*m, by simp,h⟩
  · exact ⟨18*m, by simp,h⟩

theorem all_pairs {m : ℕ} (hm : 0 < m) (hn : 2*(20*m)^2 ≤ n)
    (size : 10000 ≤ A*(19*m)) (u : ℕ) (c : Col n) :
    ∃ l ∈ ({20*m,19*m,18*m} : Finset ℕ), ∀ (b : Bool) (i : ℕ)
      (S S' : Edge (20*m)) (F F' : Pattern (20*m)),
      let s := u*2^i
      Opt n (20*m) l A s c b S F → Opt n (20*m) l A (2*s) c b S' F' →
      100*Separate161.pair n (20*m) A s c b S S' F F' ≤ 59*((A:ℝ)*l) := by
  obtain ⟨l,hl,h⟩ := three_sizes hm hn size u c
  refine ⟨l,hl,?_⟩
  intro b i S T F G s p q
  have sum := h b i S T F G p q
  change 100*(s*holes S F + 2*(s*holes T G)) ≤ 59*(A*l) at sum
  rw [← Nat.mul_assoc 2] at sum
  calc
    _ ≤ 100*(↑(s*holes S F + 2*s*holes T G : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Separate161.pair_le ..) (by norm_num)
    _ ≤ _ := by exact_mod_cast sum

end Size161

#print axioms Size161.original
#print axioms Size161.exists_opt
#print axioms Size161.bits
#print axioms Size161.shrink
#print axioms Size161.separated_sizes
#print axioms Size161.two_sizes
#print axioms Size161.three_sizes
#print axioms Size161.all_pairs
