/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | An error guarantee from few link patterns
@Nerfvuoefvbuof with Codex

Partial result. See Traces.md for the quantifiers and the remaining problem.
-/
import Erdos161Lists

open Finset Transfer161 Local161 Rows161
open scoped Classical
namespace Trace161

variable {n r b q : ℕ}

/-- Finite pigeonholing, allowing a codomain of signatures or pairs of data. -/
private lemma block_fiber {n : ℕ} {β : Type} [DecidableEq β] {I : Finset (Fin n)}
    (hI : I.Nonempty) (W : Finset β) (f : Fin n → β) (hf : ∀ x ∈ I, f x ∈ W) :
    ∃ w ∈ W, I.card ≤ W.card * (I.filter (fun x => f x = w)).card := by
  obtain ⟨x,hx⟩ := hI
  have hW : W.Nonempty := ⟨f x, hf x hx⟩
  obtain ⟨w,hw,hm⟩ := W.exists_max_image
    (fun y => (I.filter fun z => f z = y).card) hW
  refine ⟨w,hw,?_⟩
  calc
    I.card = ∑ _z ∈ I, (1 : ℕ) := by simp
    _ = ∑ z ∈ I, ∑ y ∈ W, if f z = y then 1 else 0 := by
      refine sum_congr rfl fun z hz => ?_
      simp [hf z hz]
    _ = ∑ y ∈ W, (I.filter (fun z => f z = y)).card := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (card_filter _ _).symm
    _ ≤ ∑ _y ∈ W, (I.filter (fun z => f z = w)).card := sum_le_sum hm
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- In a pool of q*b vertices each outside vertex has b neighbors with
    the same colors to all anchors. Pigeonhole the neighbors and colors together. -/
lemma limited_step {n q b l : ℕ} {U S : Finset (Fin n)} (c : Col n)
    (hb : 0 < b) (hq : 0 < q) (hl : S.card ≤ l)
    (hp : ∀ z : Fin n, (univ.image fun y : Fin n => fun w : ↥S => c {w.val,y,z}).card ≤ q) (hu : 2*2^l*(q*b)^b ≤ U.card) :
    ∃ Y Z : Finset (Fin n), ∃ h : Fin n → Bool,
      Y ⊆ U ∧ Z ⊆ U ∧ Disjoint Y Z ∧ Y.card = b ∧
      U.card ≤ 2*2^l*(q*b)^b * Z.card ∧
      (∀ w ∈ S, ∀ y ∈ Y, ∀ z ∈ Z, c {w,y,z} = h w) := by
  have qpos : 0 < q := hq
  have qbpos : 0 < q*b := Nat.mul_pos qpos hb
  have cost : q*b ≤ 2^l*(q*b)^b := by
    calc
      q*b = (q*b)^1 := (pow_one _).symm
      _ ≤ (q*b)^b := Nat.pow_le_pow_right qbpos hb
      _ ≤ 2^l*(q*b)^b := Nat.le_mul_of_pos_left _ (by positivity)
  rw [Nat.mul_assoc 2 (2^l)] at hu
  obtain ⟨I,hI,hsize⟩ := exists_subset_card_eq (show q*b ≤ U.card by omega)
  have hne : I.Nonempty := card_pos.mp (hsize.symm ▸ qbpos)
  let W := (univ : Finset (↥S → Bool))
  have hW : W.card ≤ 2^l := by
    unfold W
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hl
  let sig (z y : Fin n) (w : ↥S) := c {w.val,y,z}
  have one (z : Fin n) : ∃ Y : Finset (Fin n), ∃ h : ↥S → Bool,
      Y ∈ I.powersetCard b ∧ ∀ y ∈ Y, sig z y = h := by
    obtain ⟨h,_,hh⟩ := block_fiber hne (univ.image (sig z)) (sig z)
      (fun y _ => mem_image.mpr ⟨y,mem_univ _,rfl⟩)
    have enough : b ≤ (I.filter (fun y => sig z y = h)).card := by
      apply Nat.le_of_mul_le_mul_left _ qpos
      exact hsize.symm.le.trans (hh.trans (Nat.mul_le_mul_right _ (hp z)))
    obtain ⟨Y,hY,hcard⟩ := exists_subset_card_eq enough
    exact ⟨Y,h,mem_powersetCard.mpr ⟨hY.trans (filter_subset _ _),hcard⟩,
      fun y hy => (mem_filter.mp (hY hy)).2⟩
  choose Y h hY hsig using one
  let data (z : Fin n) := (h z, Y z)
  have rem : (U \ I).card = U.card - q*b := by rw [card_sdiff_of_subset hI,hsize]
  have hnrem : (U \ I).Nonempty := card_pos.mp (by omega)
  obtain ⟨⟨f,A⟩,hf,hlarge⟩ := block_fiber hnrem (W ×ˢ I.powersetCard b) data
    (fun z _ => mem_product.mpr ⟨mem_univ _,hY z⟩)
  let Z := (U \ I).filter (fun z => data z = (f,A))
  obtain ⟨ha,hacard⟩ := mem_powersetCard.mp (mem_product.mp hf).2
  have hz : Z ⊆ U \ I := filter_subset _ _
  refine ⟨A,Z,(fun w => if hw : w ∈ S then f ⟨w,hw⟩ else false),
    ha.trans hI, hz.trans sdiff_subset, ?_, hacard, ?_, ?_⟩
  · exact disjoint_left.mpr fun x hx hxz => (mem_sdiff.mp (hz hxz)).2 (ha hx)
  · have hcost : (W ×ˢ I.powersetCard b).card ≤ 2^l*(q*b)^b := by
      rw [card_product, card_powersetCard, hsize]
      exact Nat.mul_le_mul hW (Nat.choose_le_pow _ _)
    have hstep : (U \ I).card ≤ 2^l*(q*b)^b * Z.card :=
      hlarge.trans (Nat.mul_le_mul_right Z.card hcost)
    rw [Nat.mul_assoc 2 (2^l), Nat.mul_assoc 2]
    omega
  · intro w hw y hy z hz'
    have eq : (h z, Y z) = (f,A) := (mem_filter.mp hz').2
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    simp only [dif_pos hw, ← h1]
    exact congrFun (hsig z y (h2.symm ▸ hy)) ⟨w,hw⟩


def cost (r b q : ℕ) : ℕ := 2 * 2^(r*b) * (q*b)^b

/-- For a fixed z, only q different vectors of colors can occur on at most
    l anchors as the other endpoint varies. -/
def Low (c : Col n) (l q : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ l → ∀ z : Fin n,
    (univ.image fun y : Fin n => fun w : ↥S => c {w.val,y,z}).card ≤ q

theorem build (c : Col n) (hq : 0 < q) (hc : Low c (r*b) q) (hb : 0 < b) (V : Finset (Fin n))
    (hv : cost r b q ^ r ≤ V.card) (j : ℕ) (hj : j ≤ r) :
    ∃ X : Fin r → Finset (Fin n), ∃ g : Fin n → Fin r → Bool, ∃ U : Finset (Fin n),
      Stage c b j X g U ∧ U ⊆ V ∧ (∀ i : Fin r, i.val < j → X i ⊆ V) ∧
      cost r b q ^ (r-j) ≤ U.card := by
  induction j with
  | zero =>
    refine ⟨fun _ => ∅, fun _ _ => false, V, ?_, Subset.rfl, ?_, by simpa using hv⟩
    · constructor <;> simp
    · simp
  | succ j ih =>
    obtain ⟨X,g,U,H,hUV,hXV,hU⟩ := ih (by omega)
    let T := (univ : Finset (Fin r)).filter (fun i => i.val < j)
    let S := T.biUnion X
    have hs : S.card ≤ r*b := by
      have ht : T.card ≤ r := by simpa using card_le_univ T
      calc
        S.card ≤ ∑ i ∈ T, (X i).card := card_biUnion_le
        _ = ∑ _i ∈ T, b := sum_congr rfl (fun i hi => H.size i (mem_filter.mp hi).2)
        _ = T.card * b := by simp
        _ ≤ r*b := Nat.mul_le_mul_right b ht
    have hp : 0 < cost r b q := by unfold cost; positivity
    rw [show r-j = r-(j+1)+1 by omega, pow_succ'] at hU
    have hu : cost r b q ≤ U.card :=
      le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hU
    obtain ⟨Y,Z,h,hy,hz,hyz,hbY,hcount,hfix⟩ :=
      limited_step (U := U) (S := S) c hb hq hs (hc S hs) hu
    let X' := fun i : Fin r => if i.val = j then Y else X i
    let g' := fun x : Fin n => fun i : Fin r => if i.val = j then h x else g x i
    have old (i : Fin r) (hi : i.val < j) : X' i = X i := if_neg hi.ne
    have newrow (i : Fin r) (hi : i.val = j) : X' i = Y := if_pos hi
    refine ⟨X',g',Z,?_,hz.trans hUV,?_,Nat.le_of_mul_le_mul_left (hU.trans hcount) hp⟩
    · constructor
      · intro i hi
        by_cases e : i.val = j
        · rw [newrow i e]
          exact hbY
        · rw [old i (by omega)]
          exact H.size i (by omega)
      · intro i l hil hl
        rw [old i (by omega)]
        by_cases e : l.val = j
        · rw [newrow l e]
          exact (H.away i (by omega)).mono_right hy
        · rw [old l (by omega)]
          exact H.sep i l hil (by omega)
      · intro i hi
        by_cases e : i.val = j
        · rw [newrow i e]
          exact hyz
        · rw [old i (by omega)]
          exact (H.away i (by omega)).mono_right hz
      · intro i l hil hl x hx y hy' z hz'
        rw [old i (by omega)] at hx
        by_cases e : l.val = j
        · rw [newrow l e] at hy'
          have xS : x ∈ S :=
            mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, hx⟩
          simpa only [g', if_pos e] using hfix x xS y hy' z hz'
        · rw [old l (by omega)] at hy'
          simpa only [g', if_neg e] using H.last i l hil (by omega) x hx y hy' z (hz hz')
      · intro i l k hil hlk hk x hx y hy' z hz'
        rw [old i (by omega)] at hx
        rw [old l (by omega)] at hy'
        have e : l.val ≠ j := by omega
        by_cases ek : k.val = j
        · rw [newrow k ek] at hz'
          simpa only [g', if_neg e] using H.last i l hil (by omega) x hx y hy' z (hy hz')
        · rw [old k (by omega)] at hz'
          exact H.fixed i l k hil hlk (by omega) x hx y hy' z hz' |>.trans (if_neg e).symm
    · intro i hi
      by_cases e : i.val = j
      · rw [newrow i e]
        exact hy.trans hUV
      · rw [old i (by omega)]
        exact hXV i (by omega)

end Trace161

open Finset Transfer161 Local161 Rows161 Prefix161
open scoped Classical
namespace Trace161

variable {n t d m q r L B : ℕ}

/-- A complete d-partite monochromatic 3-graph with m vertices in each part.
    An edge uses three distinct parts. -/
theorem parts (c : Col n) (V : Finset (Fin n)) (hd : 0 < d) (hm : 0 < m)
    (hq : 0 < q) (r L : ℕ) (hr : r = 2^(4*d)) (hl : L = r^3*m)
    (hc : Low c (r*L) q) (hv : cost r L q ^ r ≤ V.card) :
    ∃ b : Bool, ∃ f : (Fin d × Fin m) ↪ Fin n, (∀ i, f i ∈ V) ∧
      ∀ i j k : Fin d × Fin m, i.1 < j.1 → j.1 < k.1 → c {f i,f j,f k} = b := by
  have hL : 0 < L := by rw [hl,hr]; positivity
  obtain ⟨X,g,U,H,_,subV,_⟩ := build c hq hc hL V hv r le_rfl
  obtain ⟨I,b,Y,hi,hy,hg⟩ :=
    select_rows hd hm (r := r) hr (b := L) hl X (fun i => H.size i i.isLt) g
  let u := I.orderEmbOfFin hi
  have hu (i : Fin d) : u i ∈ I := I.orderEmbOfFin_mem hi i
  let v (i : Fin d) := (Y (u i)).orderEmbOfFin (hy _ (hu i)).2
  let f (i : Fin d × Fin m) := v i.1 i.2
  have iny (i : Fin d × Fin m) : f i ∈ Y (u i.1) :=
    (Y (u i.1)).orderEmbOfFin_mem _ _
  have inx (i : Fin d × Fin m) : f i ∈ X (u i.1) := (hy _ (hu _)).1 (iny i)
  have diff (i j : Fin d × Fin m) (h : i.1 < j.1) : f i ≠ f j := by
    intro e
    have hxi := inx i
    rw [e] at hxi
    exact (disjoint_left.mp (H.sep _ _ (u.strictMono h) (u j.1).isLt)) hxi (inx j)
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    rcases lt_trichotomy i j with h | h | h
    · exact (diff (i,x) (j,y) h e).elim
    · subst j
      have : x = y := (v i).injective e
      rw [this]
    · exact (diff (j,y) (i,x) h e.symm).elim
  refine ⟨b,⟨f,inj⟩,fun i => subV _ (u i.1).isLt (inx i),?_⟩
  intro i j k hij hjk
  exact (H.fixed _ _ _ (u.strictMono hij) (u.strictMono hjk) (u k.1).isLt
    _ (inx i) _ (inx j) _ (inx k)).trans (hg _ (hu _) _ (hu _) (u.strictMono hij) _ (iny i))


/-- The order imposed by the construction can be forgotten on a triple. -/
private lemma from_rows (c : Col n) (b : Bool) (f : (Fin d × Fin m) ↪ Fin n)
    (hf : ∀ i j k : Fin d × Fin m, i.1 < j.1 → j.1 < k.1 → c {f i,f j,f k} = b)
    (p : Fin t ↪ Fin d × Fin m) (e : Finset (Fin t))
    (he : e.card = 3) (hr : Rainbow p e) :
    OK c b (p.trans f) e := by
  refine ⟨(card_image_of_injective _ (p.trans f).injective).trans he,?_⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp he
  have a := hr x (by simp) y (by simp) hxy
  have a' := hr x (by simp) z (by simp) hxz
  have a'' := hr y (by simp) z (by simp) hyz
  simp only [image_insert, image_singleton, Function.Embedding.trans_apply]
  rcases lt_or_gt_of_ne a with h | h
  · rcases lt_or_gt_of_ne a'' with j | j
    · exact hf _ _ _ h j
    rw [pair_comm (f (p y))]
    rcases lt_or_gt_of_ne a' with k | k
    · exact hf _ _ _ k j
    rw [insert_comm]
    exact hf _ _ _ k h
  · rw [insert_comm]
    rcases lt_or_gt_of_ne a' with k | k
    · exact hf _ _ _ h k
    rw [pair_comm (f (p x))]
    rcases lt_or_gt_of_ne a'' with j | j
    · exact hf _ _ _ j k
    rw [insert_comm]
    exact hf _ _ _ j h


/-- A bound on single-link color vectors gives the error guarantee required
    in the prefix argument, on every sufficiently large induced subcoloring. -/
lemma covers (c : Col n) (hd : 0 < d) (hm : 0 < m)
    (hq : 0 < q) (hr : r = 2^(4*d)) (hl : L = r^3*m)
    (hc : Low c (r*L) q) (ht : t ≤ d*m) (hv : cost r L q ^ r ≤ 2^B) :
    Cover t (2^B) (t*(m-1)*t) c := by
  intro V hV
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := Fin d × Fin m)
    (by simpa using ht)
  obtain ⟨b,f,hf,hcol⟩ := parts c V hd hm hq r L hr hl hc (hv.trans hV.ge)
  refine ⟨b,p.trans f,?_,fun i => hf (p i)⟩
  refine le_trans (card_le_card ?_) (Rows161.omitted p)
  intro e he
  obtain ⟨hs,hbad⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hs, fun h => hbad (from_rows c b f hcol p e
    (mem_powersetCard.mp hs).2 h)⟩

/-- One fixed budget and one color through every start below K. -/
theorem growing {a K : ℕ} (c : Col n) (hd : 0 < d) (hm : 0 < m)
    (hq : 0 < q) (hr : r = 2^(4*d)) (hl : L = r^3*m)
    (hc : Low c (r*L) q) (ht : t ≤ d*m) (hv : cost r L q ^ r ≤ 2^B)
    (hp : 0 < t) (hn : 2*t^2 ≤ n) (htB : t ≤ 2^B) (hB : 2^B ≤ n)
    (hbudget : 4*(2+B*t+t.choose 3+K*(t*(m-1)*t)) ≤ a*t^3) :
    ∃ b : Bool, ∀ (s : ℕ), s ≤ K → ∀ (S S' : Edge t) (F F' : Pattern t),
      Best (tuples n t) c b (2^s) (2^(a*t^2)) S F →
      Best (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F' →
      20*((s:ℝ)*imbalance (tuples n t) c b (2^s) (2^(a*t^2)) S F +
        2*s*imbalance (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F') ≤
          11*((a:ℝ)*t^3) :=
  Lists161.quarter hp hn htB hB hbudget (covers c hd hm hq hr hl hc ht hv)

end Trace161

#print axioms Trace161.limited_step
#print axioms Trace161.build
#print axioms Trace161.parts
#print axioms Trace161.covers
#print axioms Trace161.growing
