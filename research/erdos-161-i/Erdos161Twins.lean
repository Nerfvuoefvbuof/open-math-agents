/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Fixed savings for two consecutive scales
@Nerfvuoefvbuof with Codex

Partial result. The uniformity-three endpoint remains unresolved.
See Twins.md for proofs and qualifications.
-/
import Erdos161Bands

/-! ## How many positions can accept a common replacement? -/

open Finset Transfer161 Local161 Rows161
open scoped Classical

namespace Twin161

def Exact {n t : ℕ} (c : Col n) (b : Bool) (S : Edge t) (F : Pattern t)
    (x : Ω n t) : Prop :=
  ∀ e ∈ S.powersetCard 3, (OK c b x e ↔ e ∈ F)

/-- A common replacement at several positions transfers any omitted triple
    through the first position to all the others outside its remaining pair. -/
lemma overlap {n t g : ℕ} {c : Col n} {b : Bool} {S : Edge t} {F : Pattern t}
    (hdeg : ∀ i ∈ S, ((S.powersetCard 3 \ F).filter fun e => i ∈ e).card ≤ g)
    (I : Edge t) (hi : I ⊆ S)
    (hpos : ∀ i ∈ I, 0 < ((S.powersetCard 3 \ F).filter fun e => i ∈ e).card)
    (x : Ω n t) (y : Fin n)
    (hx : ∀ i ∈ I, Exact c b S F (Function.update x i y)) : I.card ≤ g+2 := by
  by_cases hI : I.Nonempty
  · obtain ⟨i,hii⟩ := hI
    obtain ⟨e,he⟩ := card_pos.mp (hpos i hii)
    obtain ⟨hem,hie⟩ := mem_filter.mp he
    obtain ⟨hes,hef⟩ := mem_sdiff.mp hem
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hes
    let D := e.erase i
    have hd : D.card = 2 := by
      unfold D
      rw [card_erase_of_mem hie,hcard]
    have hds : D ⊆ S := (erase_subset _ _).trans hsub
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
    have im (j : Fin t) (hj : j ∉ D) :
        (insert j D).image (Function.update x j y) = insert y (D.image x) := by
      rw [image_insert,Function.update_self]
      congr 1
      refine image_congr fun u hu => Function.update_of_ne ?_ _ _
      exact fun heq => hj (heq ▸ hu)
    have bad : ¬ OK c b (Function.update x i y) (insert i D) := by
      have heq : insert i D = e := insert_erase hie
      rw [heq]
      exact fun h => hef ((hx i hii e hes).mp h)
    unfold OK at bad
    rw [im i (notMem_erase _ _)] at bad
    have bound : (I \ D).card ≤ g := by
      refine le_trans ?_ (hdeg a (hds ha))
      refine card_le_card_of_injOn (fun j => insert j D) ?_ ?_
      · intro j hj
        obtain ⟨hji,hjd⟩ := mem_sdiff.mp hj
        have h3 : insert j D ∈ S.powersetCard 3 := by
          refine mem_powersetCard.mpr ⟨insert_subset (hi hji) hds,?_⟩
          rw [card_insert_of_notMem hjd,hd]
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨h3,?_⟩,mem_insert_of_mem ha⟩
        intro hgood
        have ok := (hx j hji _ h3).mpr hgood
        unfold OK at ok
        rw [im j hjd] at ok
        exact bad ok
      · intro j hj k _ heq
        change insert j D = insert k D at heq
        have hmem : j ∈ insert k D := by rw [← heq]; exact mem_insert_self j D
        exact (mem_insert.mp hmem).resolve_right (mem_sdiff.mp hj).2
    have cover : I ⊆ (I \ D) ∪ D := by
      intro j hj
      by_cases h : j ∈ D
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hj,h⟩))
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add bound hd.le))
  · rw [not_nonempty_iff_eq_empty.mp hI, card_empty]
    exact Nat.zero_le _

end Twin161

/-! ## Double counting along projections -/

open Finset Transfer161 Local161 Rows161
open scoped Classical

namespace Twin161

/-- Cauchy–Schwarz on the projection forgetting coordinate i. Pairs in
the same fiber differ by an update of this coordinate. -/
lemma fiber_product {n t : ℕ} (X Y : Family n t) (h : Y ⊆ X) (i : Fin t) :
    Y.card^2 ≤ (X.image (outside ({i} : Edge t))).card *
      (∑ x ∈ X, (univ.filter (fun y : Fin n => Function.update x i y ∈ Y)).card) := by
  let p := outside (n := n) ({i} : Edge t)
  let Z := X.image p
  let f (u) := (Y.filter fun z => p z = u).card
  let g (x : Ω n t) := (univ.filter (fun y : Fin n => Function.update x i y ∈ Y)).card
  have maps : ∀ x ∈ Y, p x ∈ Z := fun x hx => mem_image_of_mem p (h hx)
  have count : Y.card = ∑ u ∈ Z, f u :=
    card_eq_sum_card_fiberwise (f := p) (t := Z) maps
  have cs : Y.card^2 ≤ Z.card * ∑ u ∈ Z, (f u)^2 := by
    rw [count]
    simpa using sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℕ)) f
  have pairs : (∑ u ∈ Z, (f u)^2) = ∑ x ∈ Y, f (p x) := by
    rw [← sum_fiberwise_of_maps_to' (s := Y) (t := Z) (g := p) maps f]
    apply sum_congr rfl
    intro u _
    rw [sum_const,smul_eq_mul,sq]
  have update (x z : Ω n t) (hz : p z = p x) : Function.update x i (z i) = z := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hj]
      exact (congrFun hz ⟨j,by simpa using hj⟩).symm
  have one (x : Ω n t) : f (p x) ≤ g x := by
    refine card_le_card_of_injOn (fun z => z i) ?_ ?_
    · intro z hz
      obtain ⟨hz,heq⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_univ _,by rwa [update x z heq]⟩
    · intro z hz w hw heq
      calc
        z = Function.update x i (z i) := (update x z (mem_filter.mp hz).2).symm
        _ = Function.update x i (w i) := by rw [show z i = w i from heq]
        _ = w := update x w (mem_filter.mp hw).2
  rw [pairs] at cs
  exact cs.trans (Nat.mul_le_mul_left _ ((sum_le_sum fun x _ => one x).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))))

/-- Count updates by their starting tuple and new value, then use the
uniform bound on the number of possible positions. -/
lemma volume {n t : ℕ} (X Y : Family n t) (I : Edge t) (M : ℕ)
    (bound : ∀ x ∈ X, ∀ y : Fin n, (I.filter fun i => Function.update x i y ∈ Y).card ≤ M) :
    (∑ i ∈ I, ∑ x ∈ X, (univ.filter fun y : Fin n => Function.update x i y ∈ Y).card) ≤
      X.card*n*M := by
  have swap (x : Ω n t) :
      (∑ i ∈ I, (univ.filter fun y : Fin n => Function.update x i y ∈ Y).card) =
      ∑ y : Fin n, (I.filter fun i => Function.update x i y ∈ Y).card := by
    have eq := sum_comm (s := I) (t := (univ : Finset (Fin n)))
      (f := fun i y => if Function.update x i y ∈ Y then 1 else (0 : ℕ))
    simpa only [sum_boole, Nat.cast_id] using eq
  rw [sum_comm]
  simp_rw [swap]
  calc
    _ ≤ ∑ _x ∈ X, ∑ _y : Fin n, M :=
      sum_le_sum fun x hx => sum_le_sum fun y _ => bound x hx y
    _ = X.card*n*M := by simp [mul_assoc]

end Twin161

/-! ## The cost of meeting omitted constraints -/

open Finset Transfer161 Local161 Rows161 Match161
open scoped Classical

namespace Twin161

/-- If the penalty dominates twice the number of omissions, at least half
the survivors miss every omitted constraint. -/
lemma dense {n t A s : ℕ} {c : Col n} {b : Bool} {S : Edge t} {F : Pattern t}
    (p : Best (tuples n t) c b (2^s) (2^A) S F) (h : 2 * holes S F ≤ 2^s) :
    let X := keep (tuples n t) c b F
    X.card ≤ 2 * (X.filter (Exact c b S F)).card := by
  intro X
  let M := S.powersetCard 3 \ F
  let U (e : Edge t) := keep (tuples n t) c b (insert e F)
  have one (e : Edge t) (he : e ∈ M) : 2^s * (U e).card ≤ X.card := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp he
    have hcmp := p.fixed (by positivity) (by positivity) (insert_subset hm p.1)
    rw [card_insert_of_notMem hn, pow_succ, mul_assoc] at hcmp
    exact Nat.le_of_mul_le_mul_left hcmp (by positivity)
  have small : 2 * (M.biUnion U).card ≤ X.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^s by positivity)
    calc
      _ = 2 * (2^s * (M.biUnion U).card) := by ac_rfl
      _ ≤ 2 * (2^s * ∑ e ∈ M, (U e).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
      _ = 2 * ∑ e ∈ M, 2^s * (U e).card := by rw [mul_sum M]
      _ ≤ 2 * ∑ _e ∈ M, X.card := Nat.mul_le_mul_left _ (sum_le_sum one)
      _ = 2 * holes S F * X.card := by rw [sum_const, smul_eq_mul, ← mul_assoc]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have sub : X ⊆ (X.filter (Exact c b S F)) ∪ M.biUnion U := by
    intro x hx
    by_cases hu : x ∈ M.biUnion U
    · exact mem_union_right _ hu
    refine mem_union_left _ (mem_filter.mpr ⟨hx,?_⟩)
    obtain ⟨hxW,hxF⟩ := mem_filter.mp hx
    intro e he
    refine ⟨fun ho => ?_,hxF e⟩
    by_contra hn
    apply hu
    refine mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨he,hn⟩,mem_filter.mpr ⟨hxW,?_⟩⟩
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact ho
    · exact hxF f hf
  have hcard := (card_le_card sub).trans (card_union_le _ _)
  omega

end Twin161

/-! ## A lower bound for each position -/

open Finset Transfer161 Local161 Rows161 Match161
open scoped Classical
namespace Twin161

variable {n t A s g d : ℕ} {c : Col n} {b : Bool} {S : Edge t} {F : Pattern t}

def deg (S : Edge t) (F : Pattern t) (i : Fin t) : ℕ :=
  ((S.powersetCard 3 \ F).filter fun e => i ∈ e).card

/-- A coordinate with d bits to spare has many replacements even after
    discarding up to half of the original family. -/
lemma coordinate (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (hw : 0 < (tuples n t).card)
    (i : Fin t) (hi : i ∈ S) (hd : A ≤ s * deg S F i + d)
    {Y : Family n t} (hy : Y ⊆ keep (tuples n t) c b F)
    (hc : (keep (tuples n t) c b F).card ≤ 2 * Y.card) :
    let X := keep (tuples n t) c b F
    (n-t+1) * X.card ≤ 4 * 2^d *
      (∑ x ∈ X, (univ.filter (fun y : Fin n => Function.update x i y ∈ Y)).card) := by
  intro X
  let P := (X.image (outside ({i} : Edge t))).card
  let Z := ∑ x ∈ X, (univ.filter (fun y : Fin n => Function.update x i y ∈ Y)).card
  have xp : 0 < X.card := mass_pos hw (by positivity) p
  have a : 2^(s*deg S F i) * ((n-t+1)*P) ≤ 2^A * X.card := by
    have h := Match161.drop p i
    dsimp only at h
    rw [if_pos hi] at h
    exact h
  have hP : (n-t+1)*P ≤ 2^d * X.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(s*deg S F i))
    rw [← mul_assoc _ (2^d) X.card, ← pow_add]
    exact a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
  have cz : X.card^2 ≤ 4 * (P*Z) := by
    calc
      _ ≤ (2*Y.card)^2 := Nat.pow_le_pow_left hc _
      _ = 4 * Y.card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (fiber_product X Y hy i)
  apply Nat.le_of_mul_le_mul_right _ xp
  calc
    _ = (n-t+1) * X.card^2 := by ring
    _ ≤ (n-t+1) * (4 * (P*Z)) := Nat.mul_le_mul_left _ cz
    _ = 4 * ((n-t+1)*P) * Z := by ring
    _ ≤ 4 * (2^d * X.card) * Z := by gcongr
    _ = _ := by unfold Z; ring

end Twin161

/-! ## Counting the positions of maximum degree -/

open Finset Transfer161 Local161 Rows161 Match161
open scoped Classical
namespace Twin161

variable {n t A s g d : ℕ} {c : Col n} {b : Bool} {S : Edge t} {F : Pattern t}

/-- Too many high-degree positions would require more mutually
    distinguishable replacements than there are vertices. -/
theorem pack (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (ht : 0 < t) (hn : 2*t ≤ n)
    (hs : 2 * holes S F ≤ 2^s) (hg : 0 < g) (ha : A ≤ s*g + d)
    (hdeg : ∀ i ∈ S, deg S F i ≤ g) :
    (S.filter (fun i => deg S F i = g)).card ≤ 8 * (g+2) * 2^d := by
  let X := keep (tuples n t) c b F
  let Y := X.filter (Exact c b S F)
  let I := S.filter (fun i => deg S F i = g)
  let Z (i : Fin t) := ∑ x ∈ X, (univ.filter (fun y : Fin n => Function.update x i y ∈ Y)).card
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    apply Fintype.card_pos_iff.mpr
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin]
    omega
  have xp : 0 < X.card := mass_pos hw (by positivity) p
  have point (x : Ω n t) (_ : x ∈ X) (y : Fin n) :
      (I.filter (fun i => Function.update x i y ∈ Y)).card ≤ g+2 := by
    refine overlap (c := c) (b := b) (F := F) hdeg _ ?_ ?_ x y ?_
    · exact (filter_subset _ _).trans (filter_subset _ _)
    · intro i hi
      change 0 < deg S F i
      rw [(mem_filter.mp (mem_filter.mp hi).1).2]
      exact hg
    · intro i hi
      exact (mem_filter.mp (mem_filter.mp hi).2).2
  have full : ∑ i ∈ I, Z i ≤ X.card*n*(g+2) := volume X Y I (g+2) point
  have lo (i : Fin t) (hi : i ∈ I) : (n-t+1)*X.card ≤ 4*2^d*Z i := by
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    exact coordinate (Y := Y) p hw i hi (by rw [eq]; exact ha) (filter_subset _ _) (dense p hs)
  have npos : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n * X.card by positivity)
  calc
    I.card * (n * X.card) ≤ I.card * ((2 * (n-t+1)) * X.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2 * (∑ _i ∈ I, (n-t+1)*X.card) := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ 2 * (∑ i ∈ I, 4*2^d*Z i) := Nat.mul_le_mul_left _ (sum_le_sum lo)
    _ = 2 * (4*2^d*(∑ i ∈ I, Z i)) := by rw [← mul_sum]
    _ ≤ 2 * (4*2^d*(X.card*n*(g+2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ full)
    _ = _ := by ring

end Twin161

/-! ## Comparing two consecutive scales -/

open Finset Transfer161 Local161 Rows161 Match161
open scoped Classical

namespace Twin161

/-- Compare consecutive prices and charge the projection loss at the higher price. -/
lemma pay_two {n t A s : ℕ} (ht : 0 < t) (hn : 2*t^2 ≤ n)
    {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (p' : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    s*holes S F + 5*s*holes S' F' ≤ A*t+1 := by
  let W := tuples n t
  let X := keep W c b F'
  let Z := (n-t+1)^t
  have hZ : 0 < Z := by unfold Z; positivity
  have htn : t ≤ n := by nlinarith
  have hw : 0 < W.card := by
    unfold W
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  have hx : 0 < X.card := mass_pos hw (by positivity) p'
  have lower : 2^(3*(2*s*holes S' F')) * Z ≤ 2^(A*S'.card) * X.card :=
    project_bound S' F' X hx (loom _ hx) (Match161.drop p')
  have upper : 2^(A*S.card) * (keep W c b F).card ≤ 2^(A*t+1) * Z := by
    have sz : S.card ≤ t := by simpa using card_le_univ S
    rw [pow_add, pow_one, mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A sz))
      ((card_filter_le ..).trans (workspace ht hn))
  have compare := p.2 S' F' p'.1
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at compare
  have powers : (2:ℕ)^(3*(2*s*holes S' F') + s*holes S F) ≤
      2^(A*t+1 + s*holes S' F') := by
    apply Nat.le_of_mul_le_mul_right _ hZ
    rw [pow_add 2 (3*(2*s*holes S' F')), pow_add 2 (A*t+1),
      mul_right_comm _ (2^(s*holes S F)) Z, mul_right_comm _ (2^(s*holes S' F')) Z]
    exact (Nat.mul_le_mul_right _ lower).trans
      (compare.trans (Nat.mul_le_mul_right _ upper))
  have costs := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers
  rw [Nat.mul_assoc 2] at costs
  rw [Nat.mul_assoc 5]
  omega

end Twin161

/-! ## A fixed saving near an integer ratio -/

open Finset Transfer161 Local161 Rows161 Match161
open scoped Classical

namespace Twin161

variable {n t A s g d : ℕ} {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}

lemma sum_degrees (S : Edge t) (F : Pattern t) :
    (∑ i ∈ S, deg S F i) = 3 * holes S F := by
  let M := S.powersetCard 3 \ F
  calc
    _ = ∑ e ∈ M, (S.filter fun v => v ∈ e).card := by
      unfold deg M
      simp_rw [card_filter]
      rw [sum_comm]
    _ = ∑ _e ∈ M, 3 := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨hes,h3⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
      have eq : (S.filter fun v => v ∈ e) = e := by
        ext v
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hes h,h⟩⟩
      rw [eq,h3]
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]; rfl

lemma degree_sum_bound (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (ht : 0 < t) (hn : 2*t ≤ n)
    (hs : 2 * holes S F ≤ 2^s) (hg : 0 < g) (ha : A ≤ s*g + d)
    (hdeg : ∀ i ∈ S, deg S F i ≤ g) :
    3 * holes S F ≤ t*(g-1) + 8 * (g+2) * 2^d := by
  have sz : S.card ≤ t := by simpa using card_le_univ S
  rw [← sum_degrees]
  calc
    _ ≤ ∑ i ∈ S, ((g-1) + if deg S F i = g then 1 else 0) := by
      apply sum_le_sum
      intro i hi
      have := hdeg i hi
      split <;> omega
    _ = S.card*(g-1) + (S.filter fun i => deg S F i = g).card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_filter]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ sz) (pack p ht hn hs hg ha hdeg)


/-- A two-scale gap at every bounded positive degree, with explicit parameters. -/
theorem saving (ht : 0 < t) (hn : 2*t^2 ≤ n) (hg : 0 < g)
    (hs : 2*g*t ≤ 2^s) (ha : g*s ≤ A) (hu : A < (g+1)*s)
    (hwidth : 32*(g+2)*2^(A-g*s) ≤ t)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (p' : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    20*g*(s*holes S F + 2*s*holes S' F') + 3*(A*t) ≤
      12*g*(A*t) + 8*g := by
  have htn : 2*t ≤ n := by nlinarith
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    apply Fintype.card_pos_iff.mpr
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin]
    omega
  have hdeg (i : Fin t) (hi : i ∈ S) : deg S F i ≤ g := by
    have hz : s * deg S F i ≤ A := degree_bound hw p hi
    by_contra! he
    have := Nat.mul_le_mul_right s (show g+1 ≤ deg S F i by omega)
    rw [Nat.mul_comm (deg S F i)] at this
    omega
  have htot : 3 * holes S F ≤ g*t := by
    rw [← sum_degrees]
    have hb := sum_le_sum (s := S) (f := deg S F) (g := fun _ => g) hdeg
    rw [sum_const, smul_eq_mul, Nat.mul_comm] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ S))
  have hd := degree_sum_bound (g := g) (d := A-g*s) p ht htn
    (by rw [Nat.mul_assoc] at hs; omega) hg (by rw [Nat.mul_comm s g]; omega) hdeg
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm t g] at hd
  have hw' : 4 * (8 * (g+2) * 2^(A-g*s)) ≤ t := by
    convert hwidth using 1
    ring
  have hh : 12*holes S F + 3*t ≤ 4*(g*t) := by
    have := Nat.mul_le_mul_right t (show 1 ≤ g from hg)
    rw [Nat.one_mul] at this
    omega
  have hx : 12*g*(s*holes S F) + 3*(A*t) ≤ 4*g*(A*t) := calc
    _ = g*s*(12*holes S F + 3*t) + 3*((A-g*s)*t) := by
      have he : g*s + (A-g*s) = A := Nat.add_sub_of_le ha
      conv => lhs; rhs; rhs; lhs; rw [← he]
      ring
    _ ≤ g*s*(4*(g*t)) + 4*g*((A-g*s)*t) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hh) (Nat.mul_le_mul_right _ (by omega))
    _ = 4*g*((g*s + (A-g*s))*t) := by ring
    _ = 4*g*(A*t) := by rw [Nat.add_sub_of_le ha]
  have hb := Nat.mul_le_mul_left (8*g) (pay_two ht hn p p')
  calc
    _ = 8*g*(s*holes S F + 5*s*holes S' F') + (12*g*(s*holes S F) + 3*(A*t)) := by ring
    _ ≤ _ := (Nat.add_le_add hb hx).trans (by ring_nf; omega)


/-- Bound the actual mean local obstruction counts, allowing arbitrary ties. -/
theorem saving_q (ht : 0 < t) (hn : 2*t^2 ≤ n) (hg : 0 < g)
    (hs : 2*g*t ≤ 2^s) (ha : g*s ≤ A) (hu : A < (g+1)*s)
    (hwidth : 32*(g+2)*2^(A-g*s) ≤ t)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (p' : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    20*(g:ℝ)*(s*imbalance (tuples n t) c b (2^s) (2^A) S F +
      2*s*imbalance (tuples n t) c b (2^(2*s)) (2^A) S' F') + 3*(A*t:ℝ) ≤
      12*(g:ℝ)*(A*t) + 8*g := by
  have h := saving ht hn hg hs ha hu hwidth p p'
  calc
    _ ≤ 20*(g:ℝ)*(s*(holes S F:ℝ) + 2*s*(holes S' F':ℝ)) + 3*(A*t:ℝ) := by
      have h₁ := imbalance_le (tuples n t) c b (2^s) (2^A) S F
      have h₂ := imbalance_le (tuples n t) c b (2^(2*s)) (2^A) S' F'
      gcongr
    _ ≤ _ := by exact_mod_cast h

/-- An explicit 0.59 bound when the first scale allows degree ten. -/
theorem fifty_nine (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (hs : 20*t ≤ 2^s) (ha : 10*s ≤ A) (hu : A < 11*s)
    (hwidth : 384*2^(A-10*s) ≤ t)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (p' : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    100*(s*imbalance (tuples n t) c b (2^s) (2^A) S F +
      2*(s:ℝ)*imbalance (tuples n t) c b (2^(2*s)) (2^A) S' F') ≤ 59*(A*t:ℝ) := by
  have h := saving_q (g := 10) ht hn (by decide) hs ha hu hwidth p p'
  have he : 1 ≤ 2^(A-10*s) := by exact Nat.one_le_pow _ _ (by decide)
  have hh : 80 ≤ A*t := by
    have h₁ : 1 ≤ A := by omega
    have h₂ : 384 ≤ t := by omega
    exact le_trans (by norm_num : 80 ≤ 1*384) (Nat.mul_le_mul h₁ h₂)
  have hb : (80:ℝ) ≤ A*t := by exact_mod_cast hh
  norm_num at h
  linarith

end Twin161

#print axioms Twin161.overlap
#print axioms Twin161.fiber_product
#print axioms Twin161.dense
#print axioms Twin161.coordinate
#print axioms Twin161.pack
#print axioms Twin161.pay_two
#print axioms Twin161.degree_sum_bound
#print axioms Twin161.saving
#print axioms Twin161.saving_q
#print axioms Twin161.fifty_nine
