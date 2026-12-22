/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | A cumulative bound for arbitrary triple colorings
@Nerfvuoefvbuof with Codex

Partial result. A complete multipartite Ramsey bound leads to an
upper bound on the total local imbalance through any specified scale.
The cubic budget only follows over the initial range in prefix_budget.
See Rows.md for proofs, references and the remaining range.
-/
import Erdos161Local

/-! ## Ramsey bound for the ordered rows -/

open Finset Mubayi.Ramsey
open scoped Classical

namespace Rows161

private lemma singleton_row {n : ℕ} {S : Finset (Fin n)}
    (p : Finset (Fin n) → Bool) (b : Bool) (hs : 0 < S.card) : Clique 2 1 p b S := by
  obtain ⟨v,hv⟩ := card_pos.mp hs
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton _, ?_⟩
  intro E he he2
  have h := card_le_card he
  rw [he2, card_singleton] at h
  omega

/-- The graph Ramsey recursion, as in the binary tree argument. -/
private lemma row_bound (a b : ℕ) : Bound 2 (a+1) (b+1) (2^(a+b)) := by
  induction a generalizing b with
  | zero =>
    intro n U h p
    exact .inl (singleton_row p false (lt_of_lt_of_le (by positivity) h))
  | succ a left =>
    induction b with
    | zero =>
      intro n U h p
      exact .inr (singleton_row p true (lt_of_lt_of_le (by positivity) h))
    | succ b right =>
      intro n U h p
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card from lt_of_lt_of_le (by positivity) h)
      have hh : 2^(a+(b+1)) + 2^(a+1+b) - 1 ≤ (U.erase v).card := by
        rw [card_erase_of_mem hv]
        rw [← Nat.add_assoc, pow_succ] at h
        rw [show a+(b+1) = a+1+b by omega]
        omega
      rcases BalanceClassification.vertices _ _ n (U.erase v) hh
          (fun E => p (insert v E)) with hl | hr
      · obtain ⟨V,hV,sz,link⟩ := hl
        rcases left (b+1) n V sz.ge p with small | done
        · exact .inl (Mubayi.Ramsey.attach p hv hV link small)
        · exact .inr (clique_mono (hV.trans (erase_subset ..)) done)
      · obtain ⟨V,hV,sz,link⟩ := hr
        rcases right n V sz.ge p with done | small
        · exact .inl (clique_mono (hV.trans (erase_subset ..)) done)
        · exact .inr (Mubayi.Ramsey.attach p hv hV link small)

/-- The matrix may be asymmetric. Only the entries above the diagonal are used. -/
lemma graph_rows {r d : ℕ} (hr : r = 2^(4*d)) (p : Fin r → Fin r → Bool) :
    ∃ I : Finset (Fin r), ∃ h : Bool, I.card = 2*d ∧
      ∀ i ∈ I, ∀ j ∈ I, i < j → p i j = h := by
  let q (S : Finset (Fin r)) := decide (∃ i ∈ S, ∃ j ∈ S, i < j ∧ p i j = true)
  have eq (i j : Fin r) (h : i < j) : q {i,j} = p i j := by
    simp [q, h, h.not_gt]
  have size : 2^(2*d + 2*d) ≤ (univ : Finset (Fin r)).card := by
    rw [card_univ, Fintype.card_fin, hr, show 2*d + 2*d = 4*d by omega]
  have found : ∃ b, Clique 2 (2*d+1) q b univ := by
    rcases row_bound (2*d) (2*d) r univ size q with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b, S, _, sz, hm⟩ := found
  obtain ⟨I, hi, hi'⟩ := exists_subset_card_eq (show 2*d ≤ S.card by omega)
  refine ⟨I, b, hi', ?_⟩
  intro i hii j hj h
  rw [← eq i j h]
  exact hm _ (insert_subset (hi hii) (singleton_subset_iff.mpr (hi hj)))
    (card_eq_two.mpr ⟨i, j, h.ne, rfl⟩)

end Rows161

/-! ## Finding a new row and the next pool -/

open Finset Transfer161
open scoped Classical

namespace Rows161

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
lemma block_step {n q b : ℕ} {U S : Finset (Fin n)} (c : Col n)
    (hb : 0 < b) (hq : 2^S.card ≤ q) (hu : 2*q*(q*b)^b ≤ U.card) :
    ∃ Y Z : Finset (Fin n), ∃ h : Fin n → Bool,
      Y ⊆ U ∧ Z ⊆ U ∧ Disjoint Y Z ∧ Y.card = b ∧
      U.card ≤ 2*q*(q*b)^b * Z.card ∧
      (∀ w ∈ S, ∀ y ∈ Y, ∀ z ∈ Z, c {w,y,z} = h w) := by
  have qpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have qbpos : 0 < q*b := Nat.mul_pos qpos hb
  have cost : q*b ≤ q*(q*b)^b := by
    calc
      q*b = (q*b)^1 := (pow_one _).symm
      _ ≤ (q*b)^b := Nat.pow_le_pow_right qbpos hb
      _ ≤ q*(q*b)^b := Nat.le_mul_of_pos_left _ qpos
  rw [Nat.mul_assoc 2 q] at hu
  obtain ⟨I,hI,hsize⟩ := exists_subset_card_eq (show q*b ≤ U.card by omega)
  have hne : I.Nonempty := card_pos.mp (hsize.symm ▸ qbpos)
  let W := (univ : Finset (↥S → Bool))
  have hW : W.card ≤ q := by
    unfold W
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact hq
  let sig (z y : Fin n) (w : ↥S) := c {w.val,y,z}
  have one (z : Fin n) : ∃ Y : Finset (Fin n), ∃ h : ↥S → Bool,
      Y ∈ I.powersetCard b ∧ ∀ y ∈ Y, sig z y = h := by
    obtain ⟨h,_,hh⟩ := block_fiber hne W (sig z) (fun _ _ => mem_univ _)
    have enough : b ≤ (I.filter (fun y => sig z y = h)).card := by
      apply Nat.le_of_mul_le_mul_left _ qpos
      exact hsize.symm.le.trans (hh.trans (Nat.mul_le_mul_right _ hW))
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
  · have hcost : (W ×ˢ I.powersetCard b).card ≤ q*(q*b)^b := by
      rw [card_product, card_powersetCard, hsize]
      exact Nat.mul_le_mul hW (Nat.choose_le_pow _ _)
    have hstep : (U \ I).card ≤ q*(q*b)^b * Z.card :=
      hlarge.trans (Nat.mul_le_mul_right Z.card hcost)
    rw [Nat.mul_assoc 2 q, Nat.mul_assoc 2]
    omega
  · intro w hw y hy z hz'
    have eq : (h z, Y z) = (f,A) := (mem_filter.mp hz').2
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    simp only [dif_pos hw, ← h1]
    exact congrFun (hsig z y (h2.symm ▸ hy)) ⟨w,hw⟩

end Rows161

/-! ## Constructing all the rows -/

open Finset Transfer161
open scoped Classical
namespace Rows161

variable {n r b : ℕ}

/-- The first j rows are finished. The color is fixed for a last
    vertex in any later finished row or anywhere in the remaining pool. -/
structure Stage (c : Col n) (b j : ℕ) (X : Fin r → Finset (Fin n))
    (g : Fin n → Fin r → Bool) (U : Finset (Fin n)) : Prop where
  size : ∀ i : Fin r, i.val < j → (X i).card = b
  sep : ∀ i l : Fin r, i < l → l.val < j → Disjoint (X i) (X l)
  away : ∀ i : Fin r, i.val < j → Disjoint (X i) U
  last : ∀ i l : Fin r, i < l → l.val < j → ∀ x ∈ X i, ∀ y ∈ X l,
    ∀ z ∈ U, c {x,y,z} = g x l
  fixed : ∀ i l k : Fin r, i < l → l < k → k.val < j →
    ∀ x ∈ X i, ∀ y ∈ X l, ∀ z ∈ X k, c {x,y,z} = g x l

def price (r b : ℕ) : ℕ := 2 * 2^(r*b) * (2^(r*b)*b)^b

theorem build_rows (c : Col n) (hb : 0 < b) (V : Finset (Fin n))
    (hv : price r b ^ r ≤ V.card) (j : ℕ) (hj : j ≤ r) :
    ∃ X : Fin r → Finset (Fin n), ∃ g : Fin n → Fin r → Bool, ∃ U : Finset (Fin n),
      Stage c b j X g U ∧ U ⊆ V ∧ (∀ i : Fin r, i.val < j → X i ⊆ V) ∧
      price r b ^ (r-j) ≤ U.card := by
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
    have hp : 0 < price r b := by unfold price; positivity
    rw [show r-j = r-(j+1)+1 by omega, pow_succ'] at hU
    have hu : price r b ≤ U.card :=
      le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hU
    obtain ⟨Y,Z,h,hy,hz,hyz,hbY,hcount,hfix⟩ :=
      block_step (U := U) (S := S) c hb (Nat.pow_le_pow_right (by decide : 0 < 2) hs) hu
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

end Rows161

/-! ## Counting choices of one representative per row -/

open Finset
open scoped Classical

namespace Rows161

/-- A product with fewer than d large factors among the chosen 2d loses a
factor of r³ at least d times. -/
private lemma few_rows {n r d b m : ℕ} (hb : b = r^3*m)
    (X : Fin r → Finset (Fin n)) (hx : ∀ i, (X i).card = b)
    (A : Fin r → Finset (Fin n)) (ha : ∀ i, A i ⊆ X i)
    (I : Finset (Fin r)) (hi : I.card = 2*d)
    (hfew : (I.filter fun i => m ≤ (A i).card).card < d) :
    (r^3)^d * (Fintype.piFinset A).card ≤ b^r := by
  have bad : d ≤ (I.filter fun i => ¬ m ≤ (A i).card).card := by
    have h := card_filter_add_card_filter_not (s := I) (fun i => m ≤ (A i).card)
    omega
  obtain ⟨J,hJ,hsize⟩ := exists_subset_card_eq bad
  have hprod : (∏ i : Fin r, (if i ∈ J then r^3 else 1) * (A i).card) ≤
      ∏ _i : Fin r, b := by
    apply prod_le_prod'
    intro i _
    by_cases hij : i ∈ J
    · rw [if_pos hij, hb]
      exact Nat.mul_le_mul_left _ (lt_of_not_ge (mem_filter.mp (hJ hij)).2).le
    · rw [if_neg hij, one_mul, ← hx i]
      exact card_le_card (ha i)
  rw [prod_mul_distrib, prod_ite_mem univ J (fun _ => r^3), univ_inter, prod_const,
      hsize, prod_const, card_univ, Fintype.card_fin] at hprod
  rw [Fintype.card_piFinset]
  exact hprod

/-- Select d rows with m entries in each so that the entries have a
single color against all the later selected rows. -/
lemma select_rows {n r d b m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hr : r = 2^(4*d)) (hb : b = r^3*m)
    (X : Fin r → Finset (Fin n)) (hx : ∀ i, (X i).card = b)
    (g : Fin n → Fin r → Bool) :
    ∃ I : Finset (Fin r), ∃ h : Bool, ∃ Y : Fin r → Finset (Fin n),
      I.card = d ∧ (∀ i ∈ I, Y i ⊆ X i ∧ (Y i).card = m) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ Y i, g x j = h) := by
  let A (I : Finset (Fin r)) (h : Bool) (i : Fin r) :=
    if i ∈ I then (X i).filter (fun x => ∀ j ∈ I, i < j → g x j = h) else X i
  have hsub (I : Finset (Fin r)) (h : Bool) (i : Fin r) : A I h i ⊆ X i := by
    unfold A
    split
    · exact filter_subset _ _
    · exact Subset.rfl
  let P := (univ : Finset (Fin r)).powersetCard (2*d) ×ˢ (univ : Finset Bool)
  let C (z : Finset (Fin r) × Bool) := Fintype.piFinset (A z.1 z.2)
  have cover : Fintype.piFinset X ⊆ P.biUnion C := by
    intro f hf
    obtain ⟨I,h,hI,hp⟩ := graph_rows hr (fun i j => g (f i) j)
    apply mem_biUnion.mpr
    refine ⟨(I,h),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hI⟩,
      mem_univ _⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    change f i ∈ A I h i
    unfold A
    split
    · rename_i hi
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hf i,hp i hi⟩
    · exact Fintype.mem_piFinset.mp hf i
  have hcount : b^r ≤ ∑ z ∈ P, (C z).card := by
    have h := (card_le_card cover).trans card_biUnion_le
    simpa only [Fintype.card_piFinset X, hx, prod_const, card_univ, Fintype.card_fin] using h
  have hrl : 2 < r := by
    rw [hr]
    have h : 4*d < 2^(4*d) := Nat.lt_pow_self (by decide)
    omega
  have hP : P.card < (r^3)^d := by
    unfold P
    rw [card_product, card_powersetCard, card_univ, Fintype.card_fin, card_univ,
      Fintype.card_bool, ← pow_mul]
    calc
      r.choose (2*d) * 2 ≤ r^(2*d) * 2 := Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)
      _ < r^(2*d) * r := Nat.mul_lt_mul_of_pos_left hrl (by positivity)
      _ = r^(2*d+1) := (pow_succ _ _).symm
      _ ≤ r^(3*d) := Nat.pow_le_pow_right (by omega) (by omega)
  have plenty : ∃ z ∈ P, d ≤ (z.1.filter fun i => m ≤ (A z.1 z.2 i).card).card := by
    by_contra! h
    have hsmall : (r^3)^d * b^r ≤ P.card * b^r := by
      calc
        (r^3)^d * b^r ≤ (r^3)^d * ∑ z ∈ P, (C z).card := Nat.mul_le_mul_left _ hcount
        _ = ∑ z ∈ P, (r^3)^d * (C z).card := mul_sum ..
        _ ≤ ∑ _z ∈ P, b^r := by
          apply sum_le_sum
          intro z hz
          have hi := (mem_powersetCard.mp (mem_product.mp hz).1).2
          exact few_rows hb X hx _ (hsub z.1 z.2) z.1 hi (h z hz)
        _ = P.card * b^r := sum_const_nat (fun _ _ => rfl)
    have hbpos : 0 < b := by rw [hb]; positivity
    exact (Nat.mul_lt_mul_of_pos_right hP (by positivity : 0 < b^r)).not_ge hsmall
  obtain ⟨⟨I,h⟩,_,hlarge⟩ := plenty
  obtain ⟨J,hJ,hs⟩ := exists_subset_card_eq hlarge
  have hrows : ∀ i ∈ J, ∃ Y ⊆ A I h i, Y.card = m := by
    intro i hi
    exact exists_subset_card_eq (mem_filter.mp (hJ hi)).2
  choose! Y hY hsize using hrows
  refine ⟨J,h,Y,hs,fun i hi => ⟨(hY i hi).trans (hsub I h i),hsize i hi⟩,?_⟩
  intro i hi j hj hij x hx'
  have hxi := hY i hi hx'
  have hiI : i ∈ I := (mem_filter.mp (hJ hi)).1
  have hjI : j ∈ I := (mem_filter.mp (hJ hj)).1
  rw [show A I h i = _ from if_pos hiI] at hxi
  exact (mem_filter.mp hxi).2 j hjI hij

end Rows161

/-! ## Bounding the number of vertices required -/

namespace Rows161

/-- Absorb the row construction's multiplicative losses into a quadratic
exponent in the row length. -/
lemma price_exponent {d m r b : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hr : r = 2^(4*d)) (hb : b = r^3*m) :
    (2 * 2^(r*b) * (2^(r*b)*b)^b)^r ≤ 2^(2^(34*d)*m^2) := by
  have rp : 0 < r := by rw [hr]; positivity
  have bp : 0 < b := by rw [hb]; positivity
  have cost : 1 + r*b + (r*b + b)*b ≤ 4 * (r*b*b) := by
    have step := Nat.le_mul_of_pos_right (r*b) bp
    have big : 0 < r*b*b := by positivity
    have aux : b*b ≤ r*b*b := Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left b rp)
    rw [add_mul]
    omega
  calc
    _ ≤ (2 * 2^(r*b) * (2^(r*b)*2^b)^b)^r := by
      gcongr
      exact Nat.lt_two_pow_self.le
    _ = 2^((1 + r*b + (r*b + b)*b)*r) := by
      rw [pow_mul (2 : ℕ) (1 + r*b + (r*b + b)*b) r, pow_add, pow_add, pow_one,
        pow_mul (2 : ℕ) (r*b + b) b, pow_add]
    _ ≤ 2^(4*r^2*b^2) := by
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.mul_le_mul_right r cost).trans_eq (by ring)
    _ = 2^(4*r^8*m^2) := by rw [hb]; congr 1; ring
    _ = 2^(2^(2 + 4*d*8)*m^2) := by
      rw [hr, pow_add (2 : ℕ) 2, pow_mul (2 : ℕ) (4*d) 8]
      rfl
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Rows161

/-! ## Monochromatic multipartite triples -/

open Finset Transfer161
open scoped Classical
namespace Rows161

variable {n t d m : ℕ}

/-- A complete d-partite monochromatic 3-graph with m vertices in each part.
    An edge uses three distinct parts. -/
theorem multipartite (c : Col n) (V : Finset (Fin n)) (hd : 0 < d) (hm : 0 < m)
    (hv : 2^(2^(34*d)*m^2) ≤ V.card) :
    ∃ b : Bool, ∃ f : (Fin d × Fin m) ↪ Fin n, (∀ i, f i ∈ V) ∧
      ∀ i j k : Fin d × Fin m, i.1 < j.1 → j.1 < k.1 → c {f i,f j,f k} = b := by
  let r := 2^(4*d)
  let L := r^3*m
  have hL : 0 < L := by unfold L r; positivity
  have hv' : price r L ^ r ≤ V.card := (price_exponent hd hm rfl rfl).trans hv
  obtain ⟨X,g,U,H,_,subV,_⟩ := build_rows c hL V hv' r le_rfl
  obtain ⟨I,b,Y,hi,hy,hg⟩ :=
    select_rows hd hm (r := r) rfl (b := L) rfl X (fun i => H.size i i.isLt) g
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

end Rows161

/-! ## Counting injections by incidences -/

open Finset
open scoped Classical

namespace Rows161

/-- If each M-set contains an embedding in one of two families, at least one
family accounts for a fraction of at least 1/(2 M^t) of all embeddings. -/
lemma cover {n t M : ℕ} (ht : t ≤ M) (hn : M ≤ n)
    (P : Bool → (Fin t ↪ Fin n) → Prop)
    (h : ∀ V : Finset (Fin n), V.card = M →
      ∃ b : Bool, ∃ f : Fin t ↪ Fin n, P b f ∧ ∀ i, f i ∈ V) :
    ∃ b : Bool, Fintype.card (Fin t ↪ Fin n) ≤
      2 * M^t * ((univ : Finset (Fin t ↪ Fin n)).filter (P b)).card := by
  let A := (univ : Finset (Fin n)).powersetCard M
  let good (b : Bool) := (univ : Finset (Fin t ↪ Fin n)).filter (P b)
  let K := good false ∪ good true
  let extd (f : Fin t ↪ Fin n) := A.filter (univ.map f ⊆ ·)
  have hcover : A ⊆ K.biUnion extd := by
    intro V hV
    obtain ⟨b,f,hf,hm⟩ := h V (mem_powersetCard.mp hV).2
    have hf' : f ∈ good b := mem_filter.mpr ⟨mem_univ _,hf⟩
    have hk : f ∈ K := by
      cases b
      · exact mem_union_left _ hf'
      · exact mem_union_right _ hf'
    refine mem_biUnion.mpr ⟨f,hk,mem_filter.mpr ⟨hV,?_⟩⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact hm i
  have hsize (f : Fin t ↪ Fin n) (_hf : f ∈ K) :
      (extd f).card ≤ (n-t).choose (M-t) := by
    have sz : (univ.map f).card = t := by simp
    unfold extd A
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (sz.le.trans ht), sz]
    simp
  have hcard := (card_le_card hcover).trans (card_biUnion_le_card_mul K extd _ hsize)
  have hraw : n.choose M ≤ K.card * (n-t).choose (M-t) := by simpa [A] using hcard
  have hbig : n.choose t ≤ K.card * M.choose t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : M-t ≤ n-t))
    calc
      n.choose t * (n-t).choose (M-t) = n.choose M * M.choose t :=
        (Nat.choose_mul (n := n) ht).symm
      _ ≤ K.card * (n-t).choose (M-t) * M.choose t := Nat.mul_le_mul_right _ hraw
      _ = _ := by ac_rfl
  have hb : ∃ b, K.card ≤ 2 * (good b).card := by
    have hu : K.card ≤ (good false).card + (good true).card := card_union_le _ _
    rcases le_total (good false).card (good true).card with hle | hle
    · exact ⟨true, by omega⟩
    · exact ⟨false, by omega⟩
  obtain ⟨b,hb'⟩ := hb
  refine ⟨b,?_⟩
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]
  calc
    t.factorial * n.choose t ≤ t.factorial * (K.card * M.choose t) :=
      Nat.mul_le_mul_left _ hbig
    _ = K.card * M.descFactorial t := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ac_rfl
    _ ≤ (2 * (good b).card) * M^t := Nat.mul_le_mul hb' (Nat.descFactorial_le_pow M t)
    _ = 2 * M^t * (good b).card := by ac_rfl

end Rows161

/-! ## Bounding the number of triples using a row twice -/

open Finset
open scoped Classical

namespace Rows161

def Rainbow {t d m : ℕ} (p : Fin t ↪ Fin d × Fin m) (e : Finset (Fin t)) : Prop :=
  ∀ i ∈ e, ∀ j ∈ e, i ≠ j → (p i).1 ≠ (p j).1

/-- Specify a non-rainbow triple by one position, a different position in
    the same row of the embedding, and the remaining position. -/
lemma omitted {t d m : ℕ} (p : Fin t ↪ Fin d × Fin m) :
    (((univ : Finset (Fin t)).powersetCard 3).filter (fun e => ¬ Rainbow p e)).card ≤
      t * (m-1) * t := by
  let row (i : Fin t) := univ.filter fun j => (p j).1 = (p i).1
  have size (i : Fin t) : ((row i).erase i).card ≤ m-1 := by
    have hi : i ∈ row i := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [card_erase_of_mem hi]
    apply Nat.sub_le_sub_right
    calc
      (row i).card ≤ (univ : Finset (Fin m)).card := by
        refine card_le_card_of_injOn (fun j => (p j).2) (fun _ _ => mem_univ _) ?_
        intro j hj k hk h
        exact p.injective (Prod.ext
          ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) h)
      _ = m := by rw [card_univ, Fintype.card_fin]
  let star (i j : Fin t) := (univ : Finset (Fin t)).image fun k => insert k ({i,j} : Finset (Fin t))
  let covered (i : Fin t) := ((row i).erase i).biUnion (star i)
  have one (i : Fin t) : (covered i).card ≤ (m-1)*t := by
    have single (j : Fin t) : (star i j).card ≤ t := by
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_fin]
    calc
      (covered i).card ≤ ∑ j ∈ (row i).erase i, (star i j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ (row i).erase i, t := sum_le_sum fun j _ => single j
      _ ≤ (m-1)*t := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (size i)
  have cover : ((univ : Finset (Fin t)).powersetCard 3).filter (fun e => ¬ Rainbow p e)
      ⊆ univ.biUnion covered := by
    intro e he
    obtain ⟨he,hbad⟩ := mem_filter.mp he
    have he3 := (mem_powersetCard.mp he).2
    unfold Rainbow at hbad
    push Not at hbad
    obtain ⟨i,hi,j,hj,hne,heq⟩ := hbad
    have hrow : j ∈ (row i).erase i :=
      mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨mem_univ _,heq.symm⟩⟩
    have hp : ({i,j} : Finset (Fin t)) ⊆ e := insert_subset hi (singleton_subset_iff.mpr hj)
    have hp2 : ({i,j} : Finset (Fin t)).card = 2 := by simp [hne]
    have lone : (e \ {i,j}).card = 1 := by
      rw [card_sdiff_of_subset hp, he3, hp2]
    obtain ⟨k,hk⟩ := card_eq_one.mp lone
    obtain ⟨hke,hkp⟩ := mem_sdiff.mp (show k ∈ e \ {i,j} by rw [hk]; simp)
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,hrow,?_⟩⟩
    refine mem_image.mpr ⟨k,mem_univ _,eq_of_subset_of_card_le (insert_subset hke hp) ?_⟩
    rw [card_insert_of_notMem hkp, hp2, he3]
  refine (card_le_card cover).trans ?_
  calc
    (univ.biUnion covered).card ≤ ∑ i, (covered i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin t, (m-1)*t := sum_le_sum fun i _ => one i
    _ = t * (m-1) * t := by
      rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, Nat.mul_assoc]

end Rows161

/-! ## A common pattern on many tuples -/

open Finset Transfer161 Local161
open scoped Classical
namespace Rows161

variable {n t d m : ℕ}

/-- Sample space of all injections, viewed as functions to match the local tests. -/
noncomputable def tuples (n t : ℕ) : Family n t :=
  (univ : Finset (Fin t ↪ Fin n)).image (fun f : Fin t ↪ Fin n => (f : Fin t → Fin n))

lemma tuples_card (n t : ℕ) : (tuples n t).card = Fintype.card (Fin t ↪ Fin n) := by
  unfold tuples
  rw [card_image_of_injective _ (Function.Embedding.coe_injective (α := Fin t) (β := Fin n)), card_univ]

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

/-- A single dense family with few unconstrained triples. The positions
    and the constraints are common to the entire family. -/
theorem pattern_count (c : Col n) (hd : 0 < d) (hm : 0 < m)
    (ht : t ≤ d*m) (hn : 2^(2^(34*d)*m^2) ≤ n) :
    ∃ b : Bool, ∃ H : Pattern t, H ⊆ univ.powersetCard 3 ∧
      holes univ H ≤ t*(m-1)*t ∧
      (tuples n t).card ≤ 2^(1+2^(34*d)*m^2*t) * (keep (tuples n t) c b H).card := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := Fin d × Fin m)
    (by simpa using ht)
  let H := ((univ : Finset (Fin t)).powersetCard 3).filter (Rainbow p)
  let P (b : Bool) (f : Fin t ↪ Fin n) := ∀ e ∈ H, OK c b f e
  have hM : t ≤ 2^(2^(34*d)*m^2) := by
    have h1 : d ≤ 2^(34*d) :=
      (Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : m ≤ m^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hm
    exact (ht.trans (Nat.mul_le_mul h1 h2)).trans Nat.lt_two_pow_self.le
  have hV (V : Finset (Fin n)) (hv : V.card = 2^(2^(34*d)*m^2)) :
      ∃ b : Bool, ∃ f : Fin t ↪ Fin n, P b f ∧ ∀ i, f i ∈ V := by
    obtain ⟨b,f,hf,hc⟩ := multipartite c V hd hm hv.ge
    refine ⟨b,p.trans f,?_,fun i => hf (p i)⟩
    intro e he
    obtain ⟨he',hr⟩ := mem_filter.mp he
    exact from_rows c b f hc p e (mem_powersetCard.mp he').2 hr
  obtain ⟨b,hb⟩ := cover hM hn P hV
  refine ⟨b,H,filter_subset _ _,?_,?_⟩
  · unfold holes H
    rw [← filter_not]
    exact omitted p
  · rw [tuples_card, pow_add, pow_one, pow_mul (2 : ℕ) (2^(34*d)*m^2) t]
    refine hb.trans (Nat.mul_le_mul_left _ ?_)
    refine card_le_card_of_injOn (fun f : Fin t ↪ Fin n => (f : Fin t → Fin n)) ?_
      (Function.Embedding.coe_injective.injOn)
    intro f hf
    refine mem_filter.mpr ⟨mem_image.mpr ⟨f,mem_univ _,rfl⟩,?_⟩
    let _ : DecidablePred (P b) := fun _ => Classical.propDecidable _
    change f ∈ univ.filter (P b) at hf
    exact (mem_filter.mp hf).2

end Rows161

/-! ## Local imbalance at an optimum -/

open Finset Transfer161 Local161
open scoped Classical

namespace Rows161

/-- The expected number of local obstructions at a uniformly chosen survivor.
The average is zero when there are no survivors. -/
noncomputable def imbalance {n t : ℕ} (W : Family n t) (c : Col n) (b : Bool)
    (B R : ℕ) (S : Edge t) (F : Pattern t) : ℝ :=
  let A := keep W c b F
  let M := S.powersetCard 3 \ F
  (↑(∑ x ∈ A, (M.filter (Strong W c b F B R x)).card) : ℝ) / A.card

lemma imbalance_le {n t : ℕ} (W : Family n t) (c : Col n) (b : Bool)
    (B R : ℕ) (S : Edge t) (F : Pattern t) :
    imbalance W c b B R S F ≤ (holes S F : ℝ) := by
  let A := keep W c b F
  let M := S.powersetCard 3 \ F
  let P := Strong W c b F B R
  change (↑(∑ x ∈ A, (M.filter (P x)).card) : ℝ) / A.card ≤ M.card
  by_cases h : A.card = 0
  · simp [h]
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  apply (div_le_iff₀ hp).mpr
  have hsum : (∑ x ∈ A, (M.filter (P x)).card) ≤ M.card * A.card := by
    calc
      _ ≤ ∑ _x ∈ A, M.card := sum_le_sum fun _ _ => card_filter_le _ _
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl), mul_comm]
  exact_mod_cast hsum

/-- At an optimum, at least three quarters of the omitted constraints are
local obstructions in expectation. -/
lemma le_imbalance {n t B R : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F : Pattern t} (p : Best W c b B R S F)
    (hw : 0 < W.card) (hb : 16 ≤ B) (hr : 0 < R) :
    (3:ℝ)/4 * holes S F ≤ imbalance W c b B R S F := by
  let A := keep W c b F
  let M := S.powersetCard 3 \ F
  let P := Strong W c b F B R
  have ha : 0 < A.card := by
    have hp : 0 < B := by omega
    have he : keep W c b ∅ = W := by simp [keep]
    have h := p.2 ∅ ∅ (empty_subset _)
    rw [he] at h
    by_contra! hn
    have hz : (keep W c b F).card = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, mul_zero, zero_mul] at h
    exact (by positivity : 0 < R^(∅ : Edge t).card * W.card * B^holes S F).not_ge h
  have hrow (e : Edge t) (he : e ∈ M) :
      3 * A.card ≤ 4 * (A.filter fun x => P x e).card := by
    have h : 4 * (A.filter fun x => ¬ P x e).card ≤ A.card := p.locally hb hr he
    have hc := card_filter_add_card_filter_not (s := A) (fun x => P x e)
    omega
  have swap : (∑ x ∈ A, (M.filter (P x)).card) =
      ∑ e ∈ M, (A.filter fun x => P x e).card := by
    have h := sum_comm (s := A) (t := M) (f := fun x e => if P x e then 1 else (0 : ℕ))
    simpa only [sum_boole, Nat.cast_id] using h
  have count : M.card * (3 * A.card) ≤ 4 * ∑ x ∈ A, (M.filter (P x)).card := by
    rw [swap, mul_sum]
    simpa using sum_le_sum hrow
  have hreal : (M.card : ℝ) * (3 * A.card) ≤
      4 * (↑(∑ x ∈ A, (M.filter (P x)).card) : ℝ) := by exact_mod_cast count
  change (3:ℝ)/4 * M.card ≤ (↑(∑ x ∈ A, (M.filter (P x)).card) : ℝ) / A.card
  apply (le_div_iff₀ (by exact_mod_cast ha : 0 < (A.card : ℝ))).mpr
  linarith

end Rows161

/-! ## Telescoping without logarithms -/

open Finset Transfer161 Local161
open scoped Classical

namespace Rows161

/-- The cost of an arbitrary comparison family bounds the sum of the
    weighted omissions of all dyadic optimizers through the final scale. -/
lemma telescope {n t R K C : ℕ} {W : Family n t} {c : Col n} {b : Bool} {H : Pattern t}
    (hR : 0 < R) (hw : 0 < W.card) (hs : H ⊆ univ.powersetCard 3)
    (hc : W.card ≤ 2^C * (keep W c b H).card)
    (S : ℕ → Edge t) (F : ℕ → Pattern t)
    (h : ∀ i, i ≤ K → Best W c b (2^(6*2^i)) R (S i) (F i)) :
    (∑ i ∈ range (K+1), (6*2^i)*holes (S i) (F i)) ≤
      2*(C+(6*2^K)*holes univ H) := by
  let m (i : ℕ) := holes (S i) (F i)
  let A (i : ℕ) := R^(S i).card * (keep W c b (F i)).card
  let D := R^t * W.card
  let s (i : ℕ) := 6*2^i
  let T (k : ℕ) := ∑ i ∈ range (k+1), (3*2^i)*m i
  have step (k : ℕ) : T (k+1) = T k + s k * m (k+1) := by
    unfold T s
    rw [sum_range_succ, pow_succ]
    ring
  have twice (k : ℕ) : s (k+1) = s k + s k := by
    unfold s
    rw [pow_succ]
    ring
  have bound (k : ℕ) (hk : k ≤ K) : 2^(T k) * A k ≤ 2^(s k * m k) * D := by
    induction k with
    | zero =>
      have sz : (S 0).card ≤ t := by
        simpa using card_le_card (subset_univ (S 0))
      have a : A 0 ≤ D := Nat.mul_le_mul (Nat.pow_le_pow_right hR sz) (card_filter_le _ _)
      apply Nat.mul_le_mul _ a
      apply Nat.pow_le_pow_right (by decide)
      simp [T, s]
      omega
    | succ k ih =>
      have hk' : k ≤ K := Nat.le_of_succ_le hk
      have old : A (k+1) * 2^(s k * m k) ≤ A k * 2^(s k * m (k+1)) := by
        rw [pow_mul 2 (s k) (m k), pow_mul 2 (s k) (m (k+1))]
        exact (h k hk').2 (S (k+1)) (F (k+1)) (h (k+1) hk).1
      let P := 2^(s k * m (k+1))
      let Q := 2^(s k * m k)
      have hQ : 0 < Q := by unfold Q; positivity
      apply Nat.le_of_mul_le_mul_right _ hQ
      calc
        2^(T (k+1)) * A (k+1) * Q =
            (2^(T k) * P) * (A (k+1) * Q) := by rw [step,pow_add]; unfold P; ac_rfl
        _ ≤ (2^(T k) * P) * (A k * P) := Nat.mul_le_mul_left _ old
        _ = (2^(T k) * A k) * (P*P) := by ac_rfl
        _ ≤ (Q * D) * (P*P) := Nat.mul_le_mul_right _ (ih hk')
        _ = 2^(s (k+1) * m (k+1)) * D * Q := by
          rw [twice, add_mul, pow_add]
          unfold P
          ac_rfl
  let Q := 2^(s K * m K)
  let P := 2^(s K * holes univ H)
  have last : R^t * (keep W c b H).card * Q ≤ A K * P := by
    have cmp := (h K le_rfl).2 univ H hs
    rw [card_univ,Fintype.card_fin] at cmp
    unfold Q P
    rw [pow_mul 2 (s K) (m K), pow_mul 2 (s K) (holes univ H)]
    exact cmp
  have cmp : D * Q ≤ 2^C * (A K * P) := by
    calc
      D * Q ≤ (R^t * (2^C * (keep W c b H).card)) * Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = 2^C * (R^t * (keep W c b H).card * Q) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ last
  have positive : 0 < D * Q := by unfold D Q; positivity
  have ex : 2^(T K) ≤ 2^(C+s K*holes univ H) := by
    apply Nat.le_of_mul_le_mul_right _ positive
    calc
      2^(T K) * (D * Q) ≤ 2^(T K) * (2^C * (A K * P)) := Nat.mul_le_mul_left _ cmp
      _ = (2^(T K) * A K) * (2^C * P) := by ac_rfl
      _ ≤ (Q * D) * (2^C * P) := Nat.mul_le_mul_right _ (bound K le_rfl)
      _ = 2^(C+s K*holes univ H) * (D * Q) := by rw [pow_add]; unfold P; ac_rfl
  have small : T K ≤ C+s K*holes univ H := by
    by_contra! hlt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge ex
  refine le_trans ?_ (Nat.mul_le_mul_left 2 small)
  unfold T
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold m
  exact le_of_eq (by ring)

end Rows161

/-! ## Estimating the two costs -/

open Finset
open scoped Classical

namespace Rows161

/-- Leave room in the cubic budget for both the initial cost and the omissions. -/
lemma budget {t d m a : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) (hm : m ≤ t)
    (hm' : d*(m-1) ≤ t) (ha : 2^(34*d+6) ≤ a) {u : ℝ}
    (hu : 0 ≤ u) (hcap : 32*u ≤ (a:ℝ)*d) :
    2*(1+(2:ℝ)^(34*d)*m^2*t+u*(t:ℝ)*(m-1:ℕ)*t) ≤ (a:ℝ)/8*t^3 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  have hm₁ : (m:ℝ) ≤ t := by exact_mod_cast hm
  have hm₂ : (d:ℝ)*↑(m-1:ℕ) ≤ t := by exact_mod_cast hm'
  have ha' : (2:ℝ)^(34*d+6) ≤ a := by exact_mod_cast ha
  rw [pow_add] at ha'
  have hbase : 1 ≤ (2:ℝ)^(34*d)*(t:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ ht')
  have hsize : (2:ℝ)^(34*d)*(m:ℝ)^2*t ≤ (2:ℝ)^(34*d)*(t:ℝ)^3 := by
    calc
      _ ≤ (2:ℝ)^(34*d)*(t:ℝ)^2*t := by gcongr
      _ = _ := by ring
  have hmiss : 32*(u*(t:ℝ)*(m-1:ℕ)*t) ≤ (a:ℝ)*t^3 := by
    have scaled : 32*u/d * ((d:ℝ)*↑(m-1:ℕ)) ≤ (a:ℝ)*t :=
      (mul_le_mul_of_nonneg_left hm₂
        (div_nonneg (mul_nonneg (by norm_num) hu) hd'.le)).trans
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd').mpr hcap) (by positivity))
    calc
      _ = 32*u/d * ((d:ℝ)*↑(m-1:ℕ))*(t:ℝ)^2 := by field_simp
      _ ≤ (a:ℝ)*t*(t:ℝ)^2 := mul_le_mul_of_nonneg_right scaled (by positivity)
      _ = _ := by ring
  have hscale := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (t:ℝ)^3)
  linarith

end Rows161

/-! ## Uniformity in the choice of maximizers and the cutoff -/

open Finset Transfer161 Local161
open scoped Classical
namespace Rows161

variable {n t d m a : ℕ}

noncomputable def total (c : Col n) (b : Bool) (R K : ℕ)
    (S : ℕ → Edge t) (F : ℕ → Pattern t) : ℝ :=
  ∑ i ∈ range (K+1), ((6:ℝ)*2^i) *
    imbalance (tuples n t) c b (2^(6*2^i)) R (S i) (F i)

/-- A bound for every initial segment, every positive position weight R,
    and every choice of maximizers, with a single color for all of them. -/
theorem aggregate (c : Col n) (hd : 0 < d) (hm : 0 < m)
    (ht : t ≤ d*m) (htn : t ≤ n) (hn : 2^(2^(34*d)*m^2) ≤ n) :
    ∃ b : Bool, ∀ R K : ℕ, 0 < R → ∀ (S : ℕ → Edge t) (F : ℕ → Pattern t),
      (∀ i, i ≤ K → Best (tuples n t) c b (2^(6*2^i)) R (S i) (F i)) →
      total c b R K S F ≤
        2*(1+(2:ℝ)^(34*d)*m^2*t+(6*2^K)*(t:ℝ)*(m-1:ℕ)*t) := by
  obtain ⟨b,H,hH,hholes,hcount⟩ := pattern_count c hd hm ht hn
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  refine ⟨b,?_⟩
  intro R K hR S F h
  have hb := telescope hR hw hH hcount S F h
  have hfix := hb.trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (Nat.mul_le_mul_left (6*2^K) hholes) _))
  calc
    _ ≤ ∑ i ∈ range (K+1), ((6:ℝ)*2^i) * (holes (S i) (F i) : ℝ) :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (imbalance_le ..) (by positivity)
    _ ≤ 2*(1+(2:ℝ)^(34*d)*m^2*t+(6*2^K)*((t:ℝ)*(m-1:ℕ)*t)) := by
      exact_mod_cast hfix
    _ = _ := by ring

/-- The target cubic inequality through scale ad/32. When the part size
    is one, the omissions vanish and the cutoff is unnecessary. -/
theorem prefix_budget (c : Col n) (hd : 0 < d) (hp : 0 < t) (hm : 0 < m)
    (ht : t ≤ d*m) (hmt : m ≤ t) (hm' : d*(m-1) ≤ t) (htn : t ≤ n)
    (hn : 2^(2^(34*d)*m^2) ≤ n) (ha : 2^(34*d+6) ≤ a) :
    ∃ b : Bool, ∀ K : ℕ, (32*(6*2^K) ≤ a*d ∨ m = 1) →
      ∀ (S : ℕ → Edge t) (F : ℕ → Pattern t),
      (∀ i, i ≤ K → Best (tuples n t) c b (2^(6*2^i)) (2^(a*t^2)) (S i) (F i)) →
      total c b (2^(a*t^2)) K S F ≤ (a:ℝ)/8*t^3 := by
  obtain ⟨b,hb⟩ := aggregate c hd hm ht htn hn
  refine ⟨b,?_⟩
  intro K hK S F h
  refine (hb _ K (by positivity) S F h).trans ?_
  rcases hK with hu | h1
  · exact budget hp hd hmt hm' ha (by positivity) (by exact_mod_cast hu)
  · have aux := budget hp hd hmt hm' ha (u := 0) le_rfl (by simp; positivity)
    simpa [h1] using aux

end Rows161

#print axioms Rows161.multipartite
#print axioms Rows161.pattern_count
#print axioms Rows161.le_imbalance
#print axioms Rows161.telescope
#print axioms Rows161.aggregate
#print axioms Rows161.prefix_budget
