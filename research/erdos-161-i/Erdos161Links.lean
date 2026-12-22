/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Necessary conditions for a jump at zero for triples
@Nerfvuoefvbuof with Codex

This is a partial result. It gives two restrictions on a coloring avoiding
a prescribed monochromatic set. It does not eliminate all such colorings.
The main statements are Link161.inverse, Link161.hereditary,
Link161.concentrated_iff and Link161.jump_iff_tests. See Links.md for details.
The imported file gives the threshold reduction and its source credits.
-/
import Erdos161Multiplicity

/-! ## Extension sets and the first failed pair test -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Link161

variable {n : ℕ}

noncomputable def U (c : Finset (Fin n) → Bool) (b : Bool) (T : Finset (Fin n)) :=
  univ.filter fun x => x ∉ T ∧ Mono 3 c b (insert x T)

noncomputable def Q (c : Finset (Fin n) → Bool) (b : Bool) (T J : Finset (Fin n)) :=
  ((U c b T) ×ˢ (U c b T)).filter fun p =>
    ∀ w ∈ J, p.1 ≠ p.2 ∧ c {w,p.1,p.2} = b

lemma empty_U (c : Finset (Fin n) → Bool) (b : Bool) : U c b ∅ = univ := by
  ext x
  simp only [U, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and,
    iff_true, Mono]
  intro e he hc
  have h := card_le_card he
  simp at h
  omega

lemma degree (c : Finset (Fin n) → Bool) (b : Bool) (T : Finset (Fin n))
    (ht : T.Nonempty) :
    (Q c b T T).card = ∑ x ∈ U c b T, (U c b (insert x T)).card := by
  rw [Q, card_filter, sum_product]
  refine sum_congr rfl ?_
  intro x hx
  have hxt := (mem_filter.mp hx).2.1
  have hmx := (mem_filter.mp hx).2.2
  change (∑ y ∈ U c b T, if (∀ w ∈ T, x ≠ y ∧ c {w,x,y} = b) then 1 else 0) =
    (U c b (insert x T)).card
  rw [← card_filter]
  congr 1
  ext y
  simp only [U, mem_filter, mem_univ, true_and, mem_insert, not_or]
  constructor
  · rintro ⟨⟨hyt, hmy⟩, hxy⟩
    obtain ⟨w, hw⟩ := ht
    have hne := (hxy w hw).1
    refine ⟨⟨hne.symm, hyt⟩, ?_⟩
    intro e he hcard
    by_cases hy : y ∈ e
    · by_cases hx' : x ∈ e
      · have hy' : y ∈ e.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
        have he' : ((e.erase x).erase y).card = 1 := by
          rw [card_erase_of_mem hy', card_erase_of_mem hx', hcard]
        obtain ⟨z, hz⟩ := card_eq_one.mp he'
        have hz' : z ∈ (e.erase x).erase y := by simp [hz]
        obtain ⟨hzy, hzx, hze⟩ := (show z ≠ y ∧ z ≠ x ∧ z ∈ e by
          simpa only [mem_erase] using hz')
        have hzt : z ∈ T := by
          simpa [hzy, hzx] using he hze
        have heq : {z,x,y} = e := by
          apply eq_of_subset_of_card_le
          · simp [insert_subset_iff, hze, hx', hy]
          · rw [hcard, card_eq_three.mpr ⟨z,x,y,hzx,hzy,hne,rfl⟩]
        rw [←heq]
        exact (hxy z hzt).2
      · apply hmy e _ hcard
        rw [insert_comm] at he
        exact (subset_insert_iff_of_notMem hx').mp he
    · exact hmx e ((subset_insert_iff_of_notMem hy).mp he) hcard
  · rintro ⟨⟨hyx, hyt⟩, hm⟩
    refine ⟨⟨hyt, ?_⟩, ?_⟩
    · intro e he hcard
      rw [insert_comm] at hm
      exact hm e (he.trans (subset_insert x _)) hcard
    · intro w hw
      have hwx : w ≠ x := by rintro rfl; contradiction
      have hwy : w ≠ y := by rintro rfl; contradiction
      refine ⟨(Ne.symm hyx), hm _ ?_ (card_eq_three.mpr ⟨w,x,y,hwx,hwy,(Ne.symm hyx),rfl⟩)⟩
      simp [insert_subset_iff, hw]

lemma first_loss (c : Finset (Fin n) → Bool) (b : Bool) (T : Finset (Fin n))
    (D : ℕ) (h : D^T.card * (Q c b T T).card < (U c b T).card ^ 2) :
    ∃ x ∈ T, ∃ J ⊆ T.erase x, (U c b T).card^2 ≤ D^J.card * (Q c b T J).card ∧
      D * (Q c b T (insert x J)).card < (Q c b T J).card := by
  by_contra! hn
  have aux : ∀ S ⊆ T, (U c b T).card^2 ≤ D^S.card * (Q c b T S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [Q, sq]
    | @insert x J hx ih =>
      intro hs
      obtain ⟨hxt, hj⟩ := insert_subset_iff.mp hs
      have ih' := ih hj
      have hl := hn x hxt J (subset_erase.mpr ⟨hj,hx⟩) ih'
      rw [card_insert_of_notMem hx, pow_succ D, mul_assoc]
      exact ih'.trans (Nat.mul_le_mul_left _ hl)
  exact (aux T (Subset.refl _)).not_gt h

end Link161

/-! ## Double counting a marked clique -/

open Finset Mubayi.Ramsey
open scoped Classical

namespace Link161
variable {n : ℕ}

lemma empty_degree (c : Finset (Fin n) → Bool) (b : Bool) (hn : 2 ≤ n) :
    (U c b ∅).card ^ 2 ≤ 2 * ∑ x ∈ U c b ∅, (U c b (insert x ∅)).card := by
  have single (x : Fin n) : U c b (insert x ∅) = univ.erase x := by
    ext y
    simp only [U, mem_filter, mem_univ, mem_insert, notMem_empty, or_false,
      mem_erase, and_true, true_and, and_iff_left_iff_imp]
    intro _ e he hc
    have h := card_le_card he
    have h' := h.trans (card_insert_le y (insert x ∅))
    rw [hc, card_insert_of_notMem (notMem_empty _), card_empty] at h'
    exact False.elim (by omega)
  rw [empty_U]
  simp_rw [single, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq, mul_left_comm]
  exact Nat.mul_le_mul_left n (by omega)

noncomputable def layer (c : Finset (Fin n) → Bool) (b : Bool) (r : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard r).filter fun T => Mono 3 c b T

lemma layer_card (c : Finset (Fin n) → Bool) (b : Bool) (r : ℕ) :
    (layer c b r).card ≤ n^r := by
  unfold layer
  apply (card_filter_le _ _).trans
  simpa using (Nat.choose_le_pow n r)

/-- Count a marked monochromatic set by first deleting its marked vertex. -/
theorem reindex (c : Finset (Fin n) → Bool) (b : Bool) (r : ℕ)
    (f : Finset (Fin n) → Fin n → ℕ) :
    (∑ S ∈ layer c b r, ∑ x ∈ U c b S, f S x) =
    ∑ T ∈ layer c b (r+1), ∑ x ∈ T, f (T.erase x) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩)
    (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,x⟩ h
    obtain ⟨hs,hx⟩ := mem_sigma.mp h
    have hcard : S.card = r := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    obtain ⟨hout,hm⟩ := (mem_filter.mp hx).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, (card_insert_of_notMem hout).trans (congrArg Nat.succ hcard)⟩,
      hm⟩, mem_insert_self x S⟩
  · rintro ⟨T,x⟩ h
    obtain ⟨ht,hx⟩ := mem_sigma.mp h
    obtain ⟨hs,hm⟩ := mem_filter.mp ht
    have hcard : T.card = r + 1 := (mem_powersetCard.mp hs).2
    have he : Mono 3 c b (T.erase x) :=
      fun e he h3 => hm e (he.trans (erase_subset x T)) h3
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, ?_⟩, he⟩, mem_filter.mpr ⟨mem_univ _, notMem_erase _ _, ?_⟩⟩
    · change (T.erase x).card = r
      rw [card_erase_of_mem hx, hcard, Nat.add_sub_cancel]
    · change Mono 3 c b (insert x (T.erase x))
      rwa [insert_erase hx]
  · rintro ⟨S,x⟩ h
    have hx : x ∉ S := (mem_filter.mp (mem_sigma.mp h).2).2.1
    simp [hx]
  · rintro ⟨T,x⟩ h
    have hx : x ∈ T := (mem_sigma.mp h).2
    simp [hx]
  · rintro ⟨S,x⟩ h
    have hx : x ∉ S := (mem_filter.mp (mem_sigma.mp h).2).2.1
    simp [hx]

end Link161

/-! ## Numerical bounds for consecutive moments -/

open Finset
namespace Link161

structure Budget (k D a R : ℕ) : Prop where
  hk : 2 ≤ k
  hd : 2 ≤ D
  ha : 16 ≤ a
  big : 2*D^k ≤ a
  two : 2^k ≤ a
  eq : R = a^(4*k)

variable {k D a R r q : ℕ}

lemma budget_ok (hk : 2 ≤ k) (hd : 2 ≤ D) :
    Budget k D (16*D^k) ((16*D^k)^(4*k)) := by
  have h : 1 ≤ D^k := Nat.one_le_pow _ _ (by omega)
  exact ⟨hk,hd,by omega,by omega,(Nat.pow_le_pow_left hd _).trans (by omega), rfl⟩

lemma Budget.bound (z : Budget k D a R) : 8*a ≤ R ∧ a^6 ≤ R^2 := by
  have hk := z.hk
  have ha := z.ha
  rw [z.eq,← pow_mul]
  constructor
  · exact (show 8*a ≤ a^2 by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · exact Nat.pow_le_pow_right (by omega) (by omega)

lemma Budget.tail (z : Budget k D a R) (hq : k ≤ q) : 8*R ≤ (a^6)^q := by
  have hk := z.hk
  have ha := z.ha
  rw [z.eq,← pow_mul]
  calc
    _ ≤ a * a^(4*k) := Nat.mul_le_mul_right _ (by omega)
    _ = a^(4*k+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma Budget.step (z : Budget k D a R) (hr : r < k) (hq : q ≤ 2*k) :
    2*a^q*(r+1) ≤ R := by
  have hk := z.hk
  have ha := z.ha
  have hl := Nat.lt_two_pow_self (n:=k)
  have hb := z.two
  rw [z.eq]
  calc
    _ ≤ a*a^q*a := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ = a^(q+1+1) := by rw [pow_succ,pow_succ' a q]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- A transfer between two consecutive moments. The additive error is paid
    once for the whole layer, irrespective of the number of witnesses. -/
lemma mass_drop {A B bad n : ℕ} (hR : 1 ≤ R)
    (h1 : n^(r+(q+1)) ≤ R^r * A) (h2 : A ≤ R * B)
    (hr : r ≤ q+1)
    (h3 : R^(q+1) * (4*R*bad) ≤ R^(q+1)*A + n^r*n^(q+1)) :
    2*bad ≤ B := by
  have h4 : n^r*n^(q+1) ≤ R^(q+1)*A := by
    rw [← pow_add]
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR hr))
  have h5 : 4*R*bad ≤ 2*A := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R^(q+1) by positivity)
    rw [mul_left_comm (R^(q+1)) 2 A]
    omega
  apply Nat.le_of_mul_le_mul_left _ hR
  linarith only [h5,h2]

end Link161

/-! ## Upper and lower estimates for one extension step -/

open Finset
namespace Link161

lemma lift_weight {α : Type} (s : Finset α) (f : α → ℕ) {d a q : ℕ}
    (hq : 2 ≤ q) (ha : 2*d ≤ a) (hg : s.card^2 ≤ d * ∑ x ∈ s, f x) :
    s.card^q ≤ a^(q-1) * ∑ x ∈ s, (f x)^(q-1) := by
  obtain ⟨r, hr⟩ : ∃ r, q = r+2 := ⟨q-2, by omega⟩
  subst q
  rw [show r + 2 - 1 = r+1 by omega]
  have hpt (x : α) : a * f x * s.card^r ≤ s.card^(r+1) + a^(r+1) * (f x)^(r+1) := by
    rw [← mul_pow, pow_succ', pow_succ' (a * f x)]
    rcases le_total (a * f x) s.card with hx | hx
    · exact (Nat.mul_le_mul_right _ hx).trans (Nat.le_add_right _ _)
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx r)).trans (Nat.le_add_left _ _)
  have hs : 2 * s.card^(r+2) ≤ s.card^(r+2) + a^(r+1) * ∑ x ∈ s, (f x)^(r+1) := calc
    _ = (2 * s.card^2) * s.card^r := by rw [add_comm r, pow_add, mul_assoc]
    _ ≤ (2 * (d * ∑ x ∈ s, f x)) * s.card^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
    _ ≤ (a * ∑ x ∈ s, f x) * s.card^r := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    _ = ∑ x ∈ s, a * f x * s.card^r := by rw [mul_sum, sum_mul]
    _ ≤ ∑ x ∈ s, (s.card^(r+1) + a^(r+1) * (f x)^(r+1)) := sum_le_sum fun x _ => hpt x
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← pow_succ']
  omega

lemma small_weight {α : Type} (s : Finset α) (f : α → ℕ) {n a R q : ℕ}
    (hR : 8*a ≤ R) (ha : 2 ≤ a) (hq : 1 ≤ q) (hpow : 8*R ≤ (a^6)^q)
    (hA : a^6 ≤ R^2) (hf : ∀ x ∈ s, f x ≤ s.card)
    (hex : R^4 * (s.filter (fun x => s.card ≤ a^6 * f x ∧ n ≤ R^4 * f x)).card ≤ a*n) :
    R^(q+1) * (4*R * ∑ x ∈ s, (f x)^q) ≤ R^(q+1)*s.card^(q+1) + n^(q+1) := by
  have hpos : 0 < R := by omega
  rcases le_total (R^2 * s.card) n with h | h
  · have hc : 4*R ≤ R^(q+1) := calc
      _ ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)
    have hs : (∑ x ∈ s, (f x)^q) ≤ s.card^(q+1) := calc
      _ ≤ ∑ _x ∈ s, s.card^q := sum_le_sum fun x hx => Nat.pow_le_pow_left (hf x hx) _
      _ = _ := by rw [sum_const, smul_eq_mul, pow_succ']
    refine le_trans ?_ (Nat.le_add_left _ _)
    calc
      _ ≤ R^(q+1) * (R^(q+1) * s.card^(q+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hs)
      _ = (R^2 * s.card)^(q+1) := by rw [sq, mul_pow, mul_pow, mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_left h _
  · let P (x : α) := s.card ≤ a^6 * f x ∧ n ≤ R^4 * f x
    have he : 8 * R * (s.filter P).card ≤ s.card := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hpos 3)
      calc
        _ = 8 * (R^4 * (s.filter P).card) := by ring
        _ ≤ 8 * (a * n) := Nat.mul_le_mul_left _ hex
        _ ≤ 8 * (a * (R^2 * s.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
        _ = (8*a) * (R^2 * s.card) := by ring
        _ ≤ R * (R^2 * s.card) := Nat.mul_le_mul_right _ hR
        _ = _ := by ring
    have hpt (x : α) (hx : x ∈ s) :
        8 * R * (f x)^q ≤ s.card^q + (if P x then 8 * R * s.card^q else 0) := by
      split
      · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hf x hx) _)).trans (Nat.le_add_left _ _)
      · rename_i hbad
        have ht : a^6 * f x ≤ s.card := by
          by_contra! hb
          apply hbad
          refine ⟨hb.le, h.trans ?_⟩
          calc
            _ ≤ R^2 * (a^6 * f x) := Nat.mul_le_mul_left _ hb.le
            _ ≤ R^2 * (R^2 * f x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
            _ = _ := by ring
        rw [add_zero]
        calc
          _ ≤ (a^6)^q * (f x)^q := Nat.mul_le_mul_right _ hpow
          _ = (a^6 * f x)^q := (mul_pow _ _ _).symm
          _ ≤ _ := Nat.pow_le_pow_left ht q
    have hs : 8 * R * (∑ x ∈ s, (f x)^q) ≤ s.card^(q+1) + s.card^(q+1) := calc
      _ = ∑ x ∈ s, 8 * R * (f x)^q := mul_sum _ _ _
      _ ≤ ∑ x ∈ s, (s.card^q + (if P x then 8 * R * s.card^q else 0)) :=
        sum_le_sum hpt
      _ = s.card^(q+1) + 8 * R * (s.filter P).card * s.card^q := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
          smul_eq_mul, pow_succ' s.card q]
        ring
      _ ≤ _ := Nat.add_le_add_left ((Nat.mul_le_mul_right (s.card^q) he).trans_eq
        (pow_succ' s.card q).symm) _
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _)
    rw [mul_assoc] at hs ⊢
    omega

end Link161

/-! ## Charging a failed test to a marked pivot -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Link161
variable {n k D a R r q : ℕ} {c : Finset (Fin n) → Bool} {b : Bool}

noncomputable def moment (c : Finset (Fin n) → Bool) (b : Bool) (r q : ℕ) :=
  ∑ T ∈ layer c b r, (U c b T).card ^ q

/-- The pair tests that pass before the pivot x is tested, and the drop at x. -/
def Loss (c : Finset (Fin n) → Bool) (b : Bool) (D : ℕ)
    (S J : Finset (Fin n)) (x : Fin n) : Prop :=
  let T := insert x S
  (U c b T).card^2 ≤ D^J.card * (Q c b T J).card ∧
    D * (Q c b T (insert x J)).card < (Q c b T J).card

/-- Pivots with a common base, a common list of prior tests and a large
    extension set, in absolute terms and relative to the base. -/
noncomputable def pivots (c : Finset (Fin n) → Bool) (b : Bool)
    (D a R : ℕ) (S J : Finset (Fin n)) :=
  (U c b S).filter fun x =>
    (U c b S).card ≤ a^6 * (U c b (insert x S)).card ∧
    n ≤ R^4 * (U c b (insert x S)).card ∧ Loss c b D S J x

def Obstruction (c : Finset (Fin n) → Bool) (b : Bool) (k D a R : ℕ) :=
  ∃ S : Finset (Fin n), S.card + 2 ≤ k ∧ Mono 3 c b S ∧
    ∃ J ⊆ S, n ≤ R^4 * (pivots c b D a R S J).card

noncomputable def failedSize (c : Finset (Fin n) → Bool) (b : Bool)
    (D : ℕ) (S : Finset (Fin n)) (x : Fin n) :=
  if ∃ J ⊆ S, Loss c b D S J x then (U c b (insert x S)).card else 0

noncomputable def failedMass (c : Finset (Fin n) → Bool) (b : Bool) (D r q : ℕ) :=
  ∑ S ∈ layer c b r, ∑ x ∈ U c b S, (failedSize c b D S x)^q

lemma failed_le (c : Finset (Fin n) → Bool) (b : Bool) (D : ℕ)
    (S : Finset (Fin n)) (x : Fin n) :
    failedSize c b D S x ≤ (U c b S).card := by
  unfold failedSize
  split
  · apply card_le_card
    intro y hy
    obtain ⟨_,hnot,hm⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_univ _,fun h => hnot (mem_insert_of_mem h),?_⟩
    exact fun e he h3 => hm e (he.trans (insert_subset_insert y (subset_insert x S))) h3
  · exact Nat.zero_le _

lemma exceptional (z : Budget k D a R) (hn : 0 < n)
    (ho : ¬Obstruction c b k D a R) (hr : r+2 ≤ k)
    {S : Finset (Fin n)} (hs : S ∈ layer c b r) :
    R^4 * ((U c b S).filter fun x => (U c b S).card ≤ a^6 * failedSize c b D S x ∧
      n ≤ R^4 * failedSize c b D S x).card ≤ a*n := by
  have sz := (mem_powersetCard.mp (mem_filter.mp hs).1).2
  let B := fun J => pivots c b D a R S J
  have cover : ((U c b S).filter fun x => (U c b S).card ≤ a^6 * failedSize c b D S x ∧
      n ≤ R^4 * failedSize c b D S x) ⊆ S.powerset.biUnion B := by
    intro x hx
    obtain ⟨hu,h1,h2⟩ := mem_filter.mp hx
    unfold failedSize at h1 h2
    by_cases h : ∃ J ⊆ S, Loss c b D S J x
    · rw [if_pos h] at h1 h2
      obtain ⟨J,hj,hl⟩ := h
      exact mem_biUnion.mpr ⟨J,mem_powerset.mpr hj,mem_filter.mpr ⟨hu,h1,h2,hl⟩⟩
    · rw [if_neg h,mul_zero] at h2
      omega
  have cost (J) (hj : J ∈ S.powerset) : R^4 * (B J).card ≤ n := by
    refine le_of_not_ge fun h => ho ⟨S,by omega,(mem_filter.mp hs).2,J,mem_powerset.mp hj,h⟩
  calc
    _ ≤ R^4 * ∑ J ∈ S.powerset, (B J).card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ J ∈ S.powerset, R^4 * (B J).card := by rw [mul_sum]
    _ ≤ ∑ _J ∈ S.powerset, n := sum_le_sum cost
    _ ≤ a*n := by
      rw [sum_const,smul_eq_mul,card_powerset,sz]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) (by omega : r ≤ k)).trans z.two)

/-- A weak final pair count charges the full weight of T to some deletion. -/
lemma charge {T : Finset (Fin n)} (q : ℕ)
    (h : D^T.card * (Q c b T T).card < (U c b T).card^2) :
    (U c b T).card^q ≤ ∑ x ∈ T, (failedSize c b D (T.erase x) x)^q := by
  obtain ⟨x,hx,J,hj,h1,h2⟩ := first_loss c b T D h
  have hL : ∃ J ⊆ T.erase x, Loss c b D (T.erase x) J x :=
    ⟨J,hj,by unfold Loss; rw [insert_erase hx]; exact ⟨h1,h2⟩⟩
  have eq : failedSize c b D (T.erase x) x = (U c b T).card := by
    rw [failedSize,if_pos hL,insert_erase hx]
  exact (congrArg (fun z => z^q) eq.symm).le.trans
    (single_le_sum (f := fun y => (failedSize c b D (T.erase y) y)^q)
      (fun _ _ => Nat.zero_le _) hx)

lemma next_count (c : Finset (Fin n) → Bool) (b : Bool) (r q : ℕ) :
    (∑ S ∈ layer c b r, ∑ x ∈ U c b S, (U c b (insert x S)).card^q) =
      (r+1)*moment c b (r+1) q := by
  rw [reindex c b r (fun S x => (U c b (insert x S)).card^q),moment,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have sz := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  calc
    _ = ∑ _x ∈ T, (U c b T).card^q := sum_congr rfl fun x hx => by rw [insert_erase hx]
    _ = _ := by rw [sum_const,smul_eq_mul,sz]

end Link161

/-! ## Growth of the extension moments -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Link161
variable {n k D a R r q : ℕ} {c : Finset (Fin n) → Bool} {b : Bool}

noncomputable def marked (c : Finset (Fin n) → Bool) (b : Bool) (D r q : ℕ) :=
  ∑ T ∈ layer c b r, ∑ x ∈ T, (failedSize c b D (T.erase x) x)^q

/-- When no large set of pivots sees a common drop, deleting all possible
    pivots costs at most half the mass of the current layer. -/
lemma half_cost (z : Budget k D a R) (hn : 0 < n)
    (ho : ¬Obstruction c b k D a R) (hr : r+2 ≤ k) (hq : k ≤ q)
    (h1 : n^(r+(q+1)) ≤ R^r * moment c b r (q+1))
    (h2 : moment c b r (q+1) ≤ R * moment c b (r+1) q) :
    2 * marked c b D (r+1) q ≤ moment c b (r+1) q := by
  have hk := z.hk
  have ha := z.ha
  obtain ⟨hR,hA⟩ := z.bound
  have hmark : marked c b D (r+1) q = failedMass c b D r q :=
    (reindex c b r (fun S x => (failedSize c b D S x)^q)).symm
  rw [hmark]
  apply mass_drop (by omega : 1 ≤ R) h1 h2 (by omega)
  unfold failedMass moment
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ S ∈ layer c b r, (R^(q+1)*(U c b S).card^(q+1) + n^(q+1)) := by
      apply sum_le_sum
      intro S hs
      exact small_weight (U c b S) (failedSize c b D S) hR (by omega) (by omega)
        (z.tail hq) hA (fun x _ => failed_le c b D S x) (exceptional z hn ho hr hs)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (layer_card c b r)) _

lemma grow (z : Budget k D a R) (hn : 2 ≤ n) (hr : r < k) (hq : k ≤ q)
    (hu : q ≤ 2*k)
    (hcost : 2 * marked c b D r q ≤ moment c b r q) :
    moment c b r q ≤ R * moment c b (r+1) (q-1) := by
  have hk := z.hk
  have ha := z.ha
  have hd := z.hd
  have one (T : Finset (Fin n)) (ht : T ∈ layer c b r) :
      (U c b T).card^q ≤ (∑ x ∈ T, (failedSize c b D (T.erase x) x)^q) +
        a^(q-1) * ∑ x ∈ U c b T, (U c b (insert x T)).card^(q-1) := by
    have sz := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    by_cases bad : D^T.card * (Q c b T T).card < (U c b T).card^2
    · exact (charge q bad).trans (Nat.le_add_right _ _)
    apply le_trans _ (Nat.le_add_left _ _)
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      exact lift_weight _ _ (by omega) (by omega) (empty_degree c b hn)
    · have hgood := le_of_not_gt bad
      rw [degree c b T h] at hgood
      have hh : 2 * D^T.card ≤ a := (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by omega) (by omega : T.card ≤ k))).trans z.big
      exact lift_weight _ _ (by omega) hh hgood
  have total : moment c b r q ≤
      marked c b D r q + a^(q-1)*((r+1)*moment c b (r+1) (q-1)) := by
    have hh := sum_le_sum one
    rw [sum_add_distrib,← mul_sum,next_count] at hh
    exact hh
  calc
    _ ≤ 2 * (a^(q-1)*((r+1)*moment c b (r+1) (q-1))) := by omega
    _ = 2*a^(q-1)*(r+1)*moment c b (r+1) (q-1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (z.step hr (by omega))

/-- The exponent of the extension count decreases by one at each step.
    The total number of slots remains 2k. -/
lemma induction_bound (z : Budget k D a R) (hn : 2 ≤ n)
    (ho : ¬Obstruction c b k D a R) (hr : r ≤ k) :
    n^(2*k) ≤ R^r * moment c b r (2*k-r) ∧
    (r < k → moment c b r (2*k-r) ≤ R * moment c b (r+1) (2*k-r-1)) := by
  induction r with
  | zero =>
    have h0 : layer c b 0 = {∅} := by
      have he : Mono 3 c b ∅ := by intro e h h3; simp [subset_empty.mp h] at h3
      simp [layer,he]
    constructor
    · simp [moment,h0,empty_U]
    · intro hl
      exact grow z hn hl (by omega) (by omega) (by simp [marked,h0])
  | succ r ih =>
    obtain ⟨hprev,hi⟩ := ih (by omega)
    have hstep := hi (by omega)
    have e : 2*k-r-1 = 2*k-(r+1) := by omega
    rw [e] at hstep
    constructor
    · rw [pow_succ,mul_assoc]
      exact hprev.trans (Nat.mul_le_mul_left _ hstep)
    · intro hl
      apply grow z hn hl (by omega) (by omega)
      apply half_cost z (by omega) ho (by omega) (by omega)
      · rw [show r + (2*k-(r+1)+1) = 2*k by omega,
            show 2*k-(r+1)+1 = 2*k-r by omega]
        exact hprev
      · rw [show 2*k-(r+1)+1 = 2*k-r by omega]
        exact hstep

/-- Either a prescribed color has a k-clique, or many pivots simultaneously
    lose a factor D on the same partial link test. -/
theorem clique_or_obstruction (z : Budget k D a R) (hn : 2 ≤ n)
    (c : Finset (Fin n) → Bool) (b : Bool) :
    (∃ T : Finset (Fin n), T.card = k ∧ Mono 3 c b T) ∨ Obstruction c b k D a R := by
  by_cases ho : Obstruction c b k D a R
  · exact .inr ho
  left
  by_contra h
  have he : layer c b k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T hT
    obtain ⟨ht,hm⟩ := mem_filter.mp hT
    exact h ⟨T,(mem_powersetCard.mp ht).2,hm⟩
  have hh := (induction_bound z hn ho (le_refl k)).1
  simp only [moment,he,sum_empty,mul_zero] at hh
  exact (show 0 < n^(2*k) by positivity).not_ge hh

end Link161

/-! ## Concentration at the first slow step -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Link161
variable {n k D a R r q : ℕ} {c : Finset (Fin n) → Bool} {b : Bool}

/-- Mass of bases for which at least a 1/M share of extension pairs
    pass the whole sequence of r tests. -/
noncomputable def live (c : Finset (Fin n) → Bool) (b : Bool) (M r q : ℕ) :=
  ∑ T ∈ layer c b r,
    if (U c b T).card^2 ≤ M * (Q c b T T).card then (U c b T).card^q else 0

lemma live_bound (z : Budget k D a R) (hn : 2 ≤ n) (hr : r < k)
    (hq : k ≤ q) (hu : q ≤ 2*k) (c : Finset (Fin n) → Bool) (b : Bool) :
    a^k * live c b (D^k) r q ≤ R * moment c b (r+1) (q-1) := by
  have hk := z.hk
  have ha := z.ha
  have ht : live c b (D^k) r q ≤ a^(q-1) * ((r+1) * moment c b (r+1) (q-1)) := by
    rw [← next_count,live,mul_sum]
    apply sum_le_sum
    intro T _
    split
    · rename_i h
      rcases T.eq_empty_or_nonempty with he|he
      · subst T
        exact lift_weight _ _ (by omega) (by omega) (empty_degree c b hn)
      · rw [degree c b T he] at h
        exact lift_weight _ _ (by omega) z.big h
    · exact Nat.zero_le _
  have hscale : a^k*a^(q-1)*(r+1) ≤ R := by
    have hk' := Nat.lt_two_pow_self (n:=k)
    have hb := z.two
    rw [z.eq,← pow_add]
    calc
      _ ≤ a^(k+(q-1))*a := Nat.mul_le_mul_left _ (by omega)
      _ = a^(k+(q-1)+1) := (pow_succ ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  refine (Nat.mul_le_mul_left _ ht).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ hscale

/-- At the first sharp drop in successive moments, almost the whole
    extension-weighted layer fails the pair test. -/
theorem concentration_succ (z : Budget k D a R) (hn : 2 ≤ n)
    (h : ∀ T : Finset (Fin n), T.card = k+1 → ¬Mono 3 c b T) :
    ∃ r : ℕ, 0 < r ∧ r < k ∧
      n^(2*k) ≤ R^r * moment c b r (2*k-r) ∧
      a^k * live c b (D^k) r (2*k-r) < moment c b r (2*k-r) := by
  have hk := z.hk
  have h0 : layer c b 0 = {∅} := by
    have he : Mono 3 c b ∅ := by intro e h' h3; simp [subset_empty.mp h'] at h3
    simp [layer,he]
  by_contra! hbad
  have bound (i : ℕ) (hi : i ≤ k) : n^(2*k) ≤ R^i * moment c b i (2*k-i) := by
    induction i with
    | zero => simp [moment,h0,empty_U]
    | succ i ih =>
      have prev := ih (by omega)
      have he : moment c b i (2*k-i) ≤ R * moment c b (i+1) (2*k-i-1) := by
        by_cases hz : i = 0
        · subst i
          exact grow z hn (by omega) (by omega) (by omega) (by simp [marked,h0])
        · exact (hbad i (by omega) (by omega) prev).trans
            (live_bound z hn (by omega) (by omega) (by omega) c b)
      rw [pow_succ,mul_assoc,show 2*k-(i+1) = 2*k-i-1 by omega]
      exact prev.trans (Nat.mul_le_mul_left _ he)
  have he : moment c b k (2*k-k) = 0 := by
    apply sum_eq_zero
    intro T ht
    have sz := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    have hu : U c b T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hout,hm⟩ := (mem_filter.mp hx).2
      exact h _ (by rw [card_insert_of_notMem hout,sz]) hm
    rw [hu,card_empty,zero_pow (by omega : 2*k-k ≠ 0)]
  have hh := bound k le_rfl
  rw [he,mul_zero] at hh
  exact (show 0 < n^(2*k) by positivity).not_ge hh

/-- Excluding a k-clique in particular excludes a (k+1)-clique. -/
theorem concentration (z : Budget k D a R) (hn : 2 ≤ n)
    (h : ∀ T : Finset (Fin n), T.card = k → ¬Mono 3 c b T) :
    ∃ r : ℕ, 0 < r ∧ r < k ∧
      n^(2*k) ≤ R^r * moment c b r (2*k-r) ∧
      a^k * live c b (D^k) r (2*k-r) < moment c b r (2*k-r) := by
  apply concentration_succ z hn
  intro S hs hm
  obtain ⟨T,ht,hcard⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  exact h T hcard (fun E he => hm E (he.trans ht))

end Link161

#print axioms Link161.concentration

/-! ## Counting the surviving tests -/

open Finset Mubayi.Ramsey
open scoped Classical

namespace Link161
variable {n k D a R : ℕ} {c : Finset (Fin n) → Bool} {b : Bool}

/-- The number of ordered triples tested before imposing the pivot condition. -/
noncomputable def tested (c : Finset (Fin n) → Bool) (b : Bool)
    (S J X : Finset (Fin n)) :=
  ∑ x ∈ X, (Q c b (insert x S) J).card

/-- The number of ordered triples that also pass the pivot condition. -/
noncomputable def survived (c : Finset (Fin n) → Bool) (b : Bool)
    (S J X : Finset (Fin n)) :=
  ∑ x ∈ X, (Q c b (insert x S) (insert x J)).card

lemma discrepancy (h : Obstruction c b k D a R) (hd : 4 ≤ D) (hn : 0 < n) :
    ∃ S J X : Finset (Fin n), S.card + 2 ≤ k ∧ Mono 3 c b S ∧ J ⊆ S ∧
      X ⊆ U c b S ∧ n ≤ R^4 * X.card ∧ n^3 ≤ R^12 * D^k * tested c b S J X ∧
      D * survived c b S J X < tested c b S J X := by
  obtain ⟨S,hs,hm,J,hj,hx⟩ := h
  let X := pivots c b D a R S J
  change n ≤ R^4 * X.card at hx
  have hne : X.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, card_empty, mul_zero] at hx
    omega
  have hdj : D^J.card ≤ D^k :=
    Nat.pow_le_pow_right (by omega) ((card_le_card hj).trans (by omega))
  refine ⟨S,J,X,hs,hm,hj,filter_subset _ _,hx,?_,?_⟩
  · have point (x : Fin n) (h : x ∈ X) :
        n^2 ≤ R^8 * D^k * (Q c b (insert x S) J).card := by
      obtain ⟨_,_,hu,hl⟩ := mem_filter.mp h
      calc
        _ ≤ (R^4 * (U c b (insert x S)).card)^2 := Nat.pow_le_pow_left hu _
        _ = R^8 * (U c b (insert x S)).card^2 := by rw [mul_pow, ← pow_mul]
        _ ≤ R^8 * (D^k * (Q c b (insert x S) J).card) :=
          Nat.mul_le_mul_left _ (hl.1.trans (Nat.mul_le_mul_right _ hdj))
        _ = _ := (mul_assoc _ _ _).symm
    have total : X.card * n^2 ≤ R^8 * D^k * tested c b S J X := by
      rw [tested, mul_sum]
      simpa only [sum_const, smul_eq_mul] using sum_le_sum point
    calc
      n^3 = n * n^2 := pow_succ' n 2
      _ ≤ R^4 * X.card * n^2 := Nat.mul_le_mul_right _ hx
      _ = R^4 * (X.card * n^2) := mul_assoc _ _ _
      _ ≤ R^4 * (R^8 * D^k * tested c b S J X) := Nat.mul_le_mul_left _ total
      _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add]
  · rw [survived, tested, mul_sum]
    exact sum_lt_sum_of_nonempty hne fun _ h => (mem_filter.mp h).2.2.2.2

end Link161

/-! ## Preserving an average on equal sets -/

open Finset

namespace Link161

/-- Deleting a minimum until the prescribed size is reached preserves or
increases the mean, including for signed weights. -/
private lemma select_rows {α : Type} (V : Finset α) (m : ℕ) (hm : m ≤ V.card)
    (f : α → ℝ) :
    ∃ Y ⊆ V, Y.card = m ∧ (m : ℝ) * (∑ x ∈ V, f x) ≤
      (V.card : ℝ) * (∑ x ∈ Y, f x) := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases hm.eq_or_lt with he | hl
    · exact ⟨V, Subset.rfl, he.symm, by rw [he]⟩
    obtain ⟨x, hx, hmin⟩ := exists_min_image V f (card_pos.mp (by omega))
    have hc : (V.erase x).card + 1 = V.card := card_erase_add_one hx
    obtain ⟨Y, hy, hcard, hsum⟩ := ih (V.erase x) (erase_ssubset hx) (by omega)
    have hsub := hy.trans (erase_subset x V)
    have hsmall : (m : ℝ) * f x ≤ ∑ y ∈ Y, f y := by
      simpa only [sum_const, nsmul_eq_mul, hcard] using
        (sum_le_sum (s := Y) (f := fun _ => f x) (g := f)
          (fun y h => hmin y (hsub h)))
    have hcast : (V.card : ℝ) = ((V.erase x).card : ℝ) + 1 := by exact_mod_cast hc.symm
    refine ⟨Y, hsub, hcard, ?_⟩
    rw [← add_sum_erase V f hx, hcast, mul_add, add_mul, one_mul, add_comm _ (∑ x ∈ Y, f x)]
    exact add_le_add hsmall hsum

/-- Keep as many rows as columns while preserving the rectangle average. -/
lemma balance {α : Type} (V : Finset α) (m : ℕ) (hm : m ≤ V.card) (f : α → α → ℝ) :
    ∃ Y ⊆ V, ∃ Z ⊆ V, Y.card = m ∧ Z.card = m ∧
      (m : ℝ)^2 * (∑ y ∈ V, ∑ z ∈ V, f y z) ≤
        (V.card : ℝ)^2 * (∑ y ∈ Y, ∑ z ∈ Z, f y z) := by
  obtain ⟨Y, hY, hYm, hr⟩ := select_rows V m hm (fun y => ∑ z ∈ V, f y z)
  obtain ⟨Z, hZ, hZm, hc⟩ := select_rows V m hm (fun z => ∑ y ∈ Y, f y z)
  refine ⟨Y, hY, Z, hZ, hYm, hZm, ?_⟩
  rw [sum_comm (s := V) (t := Y), sum_comm (s := Z) (t := Y)] at hc
  rw [sq, sq, mul_assoc, mul_assoc]
  apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg m)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

end Link161

/-! ## Signed excess and the diagonal correction -/

open Finset
open scoped Classical

namespace Link161
variable {n : ℕ}

noncomputable def signal (c : Finset (Fin n) → Bool) (b : Bool)
    (S J : Finset (Fin n)) (x y z : Fin n) : ℝ :=
  if (y,z) ∈ Q c b (insert x S) J ∧ y ≠ z then
    (if c {x,y,z} = b then -1 else 1)
  else 0

lemma signal_lower (c : Finset (Fin n) → Bool) (b : Bool)
    (S J : Finset (Fin n)) (x : Fin n) :
    ((Q c b (insert x S) J).card:ℝ) -
      2*((Q c b (insert x S) (insert x J)).card:ℝ) -
      ((U c b S).card:ℝ) ≤
    ∑ y ∈ U c b S, ∑ z ∈ U c b S, signal c b S J x y z := by
  let Y := U c b S
  let T := insert x S
  have sub : U c b T ⊆ Y := by
    intro y hy
    obtain ⟨_,hnot,hm⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_univ _,fun h => hnot (mem_insert_of_mem h),?_⟩
    exact fun e he h3 => hm e (he.trans (insert_subset_insert y (subset_insert x S))) h3
  have count (K : Finset (Fin n)) :
      ((Q c b T K).card : ℝ) =
      ∑ y ∈ Y, ∑ z ∈ Y, if (y,z) ∈ Q c b T K then (1:ℝ) else 0 := by
    have inY : Q c b T K ⊆ Y ×ˢ Y := by
      intro p hp
      obtain ⟨hy,hz⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨sub hy, sub hz⟩
    have eq : ((Y ×ˢ Y).filter fun p => p ∈ Q c b T K) = Q c b T K := by
      ext p
      exact mem_filter.trans ⟨And.right,fun h => ⟨inY h,h⟩⟩
    conv_lhs => rw [←eq, ←sum_boole, sum_product]
  have diag : (Y.card:ℝ) = ∑ y ∈ Y, ∑ z ∈ Y, if y = z then (1:ℝ) else 0 := by
    calc
      _ = ∑ _y ∈ Y, (1:ℝ) := by simp
      _ = _ := by
        refine sum_congr rfl fun y hy => ?_
        simp [hy]
  rw [count J, count (insert x J), diag, mul_sum, ←sum_sub_distrib, ←sum_sub_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [mul_sum, ←sum_sub_distrib, ←sum_sub_distrib]
  refine sum_le_sum fun z hz => ?_
  have test : (y,z) ∈ Q c b T (insert x J) ↔
      (y,z) ∈ Q c b T J ∧ y ≠ z ∧ c {x,y,z} = b := by
    simp only [Q, mem_filter, forall_mem_insert]
    tauto
  simp only [test]
  unfold signal
  change (if (y,z) ∈ Q c b T J then (1:ℝ) else 0) -
      2 * (if (y,z) ∈ Q c b T J ∧ y ≠ z ∧ c {x,y,z} = b then 1 else 0) -
      (if y = z then 1 else 0) ≤
    if (y,z) ∈ Q c b T J ∧ y ≠ z then (if c {x,y,z} = b then -1 else 1) else 0
  by_cases h : (y,z) ∈ Q c b T J <;> simp only [h, true_and, false_and, if_true, if_false]
  · by_cases he : y = z
    · simp [he]
    · by_cases hc : c {x,y,z} = b <;> norm_num [he,hc]
  · split <;> norm_num

end Link161

/-! ## Explicit scales -/

namespace Link161

lemma constants {k : ℕ} (hk : 2 ≤ k) :
    ∃ a R : ℕ, Budget k 4 a R ∧ R^4 ≤ 2^(64*k^2) ∧
      4 * (a^12 * 4^k) ≤ 2^(51*k) ∧ 2^(51*k) * R^4 ≤ 2^(90*k^2) := by
  let a : ℕ := 16*4^k
  let R := a^(4*k)
  have he : a = 2^(4+2*k) := by unfold a; rw [pow_add,pow_mul]; rfl
  have hr : R^4 ≤ 2^(64*k^2) := by
    unfold R
    rw [he,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    nlinarith
  refine ⟨a,R,budget_ok hk (by decide),hr,?_,?_⟩
  · rw [he,show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    nlinarith
  · refine (Nat.mul_le_mul_left _ hr).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    nlinarith

/-- Arithmetic used to pass from a per-pivot loss to a signed excess. -/
lemma local_excess {v t u A s : ℝ} (ha : 0 ≤ A) (hv : 4*A ≤ v)
    (h1 : v^2 ≤ A*t) (h2 : 4*u < t) (h3 : t-2*u-v ≤ s) :
    v^2 ≤ 4*A*s := by
  have h4 := mul_le_mul_of_nonneg_right hv (show 0 ≤ v by linarith)
  have h5 := mul_le_mul_of_nonneg_left (show t ≤ 2*(s+v) by linarith) ha
  linarith

lemma balance_excess {v m A L F : ℝ} (hv : 0 < v) (ha : 0 ≤ A)
    (h1 : m*v^2 ≤ A*L) (h2 : m^2*L ≤ v^2*F) :
    m^3 ≤ A*F := by
  apply le_of_mul_le_mul_left _ (pow_pos hv 2)
  calc
    v^2*m^3 = m^2*(m*v^2) := by ring
    _ ≤ m^2*(A*L) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = A*(m^2*L) := by ring
    _ ≤ A*(v^2*F) := mul_le_mul_of_nonneg_left h2 ha
    _ = _ := by ring

end Link161

/-! ## Extracting witnesses from an endpoint jump -/

open Finset Mubayi.Ramsey Asymptotics Filter
namespace Link161

/-- Failure at the endpoint gives arbitrarily large forbidden clique sizes.
    The same coloring works under every injective restriction. -/
lemma far_from_quadratic {α : ℝ} (ha : 0 < α) (hu : α < 1/2)
    (h : ¬ ((fun n => (Hypergraph.balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
      (fun n => (Hypergraph.balancedColoringThreshold n 3 0 : ℝ)))) (A K : ℕ) :
    ∃ k n : ℕ, K ≤ k ∧ 2^(A*k^2) ≤ n ∧ ∃ c : Finset (Fin n) → Bool,
      ∀ (m : ℕ) (e : Fin m ↪ Fin n) (b : Bool) (T : Finset (Fin m)), T.card = k →
        ¬Mono 3 (fun E => c (E.map e)) b T := by
  have hnq : ¬ Multiplicity161.Quadratic := fun hq =>
    h ((Multiplicity161.triple_endpoint ha hu).mpr
      (Multiplicity161.quadratic_iff_cubic.mp hq))
  obtain ⟨M,hm⟩ := asymmetric 3 K K
  unfold Multiplicity161.Quadratic at hnq
  push Not at hnq
  obtain ⟨k,hk,c,hc⟩ := hnq (A+M+1) (by omega)
  let n : ℕ := 2^((A+M+1)*k^2)
  have hM : M ≤ n := by
    have h1 : A+M+1 ≤ (A+M+1)*k^2 := Nat.le_mul_of_pos_right _ (by positivity)
    exact (show M ≤ A+M+1 by omega).trans (h1.trans Nat.lt_two_pow_self.le)
  have hK : K ≤ k := by
    by_contra! hsmall
    obtain ⟨b,S,hS,hmono⟩ : ∃ b, ∃ S : Finset (Fin n), S.card = K ∧ Mono 3 c b S := by
      rcases hm n univ (by simpa using hM) c with ⟨S,_,sz,hs⟩ | ⟨S,_,sz,hs⟩
      · exact ⟨false,S,sz,hs⟩
      · exact ⟨true,S,sz,hs⟩
    obtain ⟨T,ht,sz⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
    exact hc T sz b (fun E he => hmono E (he.trans ht))
  refine ⟨k,n,hK,Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (by omega : A ≤ A+M+1)),c,?_⟩
  intro m e b T ht hmono
  apply hc (T.map e) (by rw [card_map,ht]) b
  intro E he h3
  obtain ⟨U,hu',rfl⟩ := subset_map_iff.mp he
  exact hmono U hu' (by simpa using h3)

end Link161

/-! ## A balanced three-variable discrepancy bound -/

open Finset Mubayi.Ramsey Asymptotics Filter
open scoped Classical
namespace Link161
variable {n k a R : ℕ} {c : Finset (Fin n) → Bool} {b : Bool}

/-- A signed discrepancy on three equally large sets. An ordered triple
    contributes only when it passes the three pair tests encoded by S and J.
    A positive contribution records a triple of color other than b. -/
def Biased (c : Finset (Fin n) → Bool) (b : Bool) (k : ℕ) : Prop :=
  ∃ S J X Y Z : Finset (Fin n),
    S.card + 2 ≤ k ∧ Mono 3 c b S ∧ J ⊆ S ∧
    X ⊆ U c b S ∧ Y ⊆ U c b S ∧ Z ⊆ U c b S ∧
    Y.card = X.card ∧ Z.card = X.card ∧ n ≤ 2^(64*k^2) * X.card ∧
    (X.card : ℝ)^3 ≤ (2:ℝ)^(51*k) *
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, signal c b S J x y z)

lemma pivot_excess {S J : Finset (Fin n)} (hj : J.card ≤ k)
    (hsize : 4*(a^12*4^k) ≤ (U c b S).card)
    {x : Fin n} (hx : x ∈ pivots c b 4 a R S J) :
    ((U c b S).card:ℝ)^2 ≤ 4*((a:ℝ)^12*4^k) *
      (∑ y ∈ U c b S, ∑ z ∈ U c b S, signal c b S J x y z) := by
  obtain ⟨_,hrel,_,hl⟩ := mem_filter.mp hx
  have hbound : (U c b S).card^2 ≤ a^12*4^k*(Q c b (insert x S) J).card := by
    calc
      _ ≤ (a^6*(U c b (insert x S)).card)^2 := Nat.pow_le_pow_left hrel _
      _ = a^12 * (U c b (insert x S)).card^2 := by rw [mul_pow,← pow_mul]
      _ ≤ a^12 * (4^k * (Q c b (insert x S) J).card) :=
        Nat.mul_le_mul_left _ (hl.1.trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)))
      _ = _ := (mul_assoc _ _ _).symm
  have hdrop : 4 * (Q c b (insert x S) (insert x J)).card <
      (Q c b (insert x S) J).card := hl.2
  apply local_excess (by positivity) _ _ _ (signal_lower c b S J x)
  · exact_mod_cast hsize
  · exact_mod_cast hbound
  · exact_mod_cast hdrop

lemma balance_pivots {S J X : Finset (Fin n)}
    (hx : X ⊆ U c b S) (hv : 0 < (U c b S).card)
    (hp : ∀ x ∈ X, ((U c b S).card:ℝ)^2 ≤ 4*((a:ℝ)^12*4^k) *
      (∑ y ∈ U c b S, ∑ z ∈ U c b S, signal c b S J x y z)) :
    ∃ Y ⊆ U c b S, ∃ Z ⊆ U c b S, Y.card = X.card ∧ Z.card = X.card ∧
    (X.card:ℝ)^3 ≤ 4*((a:ℝ)^12*4^k) * (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, signal c b S J x y z) := by
  let V := U c b S
  let f := fun y z => ∑ x ∈ X, signal c b S J x y z
  have rearrange (Y Z : Finset (Fin n)) :
      (∑ y ∈ Y, ∑ z ∈ Z, f y z) = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, signal c b S J x y z := by
    rw [sum_comm (s:=X) (t:=Y)]
    exact sum_congr rfl fun y _ => sum_comm
  obtain ⟨Y,hy,Z,hz,ey,ez,hh⟩ := balance V X.card (card_le_card hx) f
  rw [rearrange,rearrange] at hh
  refine ⟨Y,hy,Z,hz,ey,ez,?_⟩
  have total := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,← mul_sum] at total
  apply balance_excess _ (by positivity) total hh
  exact_mod_cast hv

/-- No k-clique forces a biased test, at an exponent linear in k for the
    relative discrepancy and quadratic in k for the size of the sets. -/
theorem inverse (hk : 2 ≤ k) (hn : 2^(90*k^2) ≤ n)
    (h : ∀ T : Finset (Fin n), T.card = k → ¬Mono 3 c b T) :
    Biased c b k := by
  obtain ⟨a,R,bd,hr,hA,hN⟩ := constants hk
  have hn2 : 2 ≤ n := by
    have hp : 0 < k := by omega
    exact (show 2 ≤ 2^(90*k^2) by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ 90*k^2 from Nat.succ_le_of_lt (by positivity))).trans hn
  have obs := (clique_or_obstruction bd hn2 c b).resolve_left
    (fun ⟨T,ht,hm⟩ => h T ht hm)
  obtain ⟨S,hs,hm,J,hj,hx⟩ := obs
  let X := pivots c b 4 a R S J
  have sub : X ⊆ U c b S := filter_subset ..
  have hpos : 0 < R := by have := bd.bound.1; have := bd.ha; omega
  have hsiz : 2^(51*k) ≤ (U c b S).card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 4)
    exact ((hN.trans hn).trans hx).trans
      ((Nat.mul_le_mul_left _ (card_le_card sub)).trans_eq (mul_comm _ _))
  have hv : 0 < (U c b S).card := lt_of_lt_of_le (by positivity) hsiz
  have hjk := (card_le_card hj).trans (by omega : S.card ≤ k)
  obtain ⟨Y,hy,Z,hz,ey,ez,hh⟩ := balance_pivots sub hv
    (J:=J) (k:=k) (a:=a) (fun _ h' => pivot_excess hjk (hA.trans hsiz) h')
  refine ⟨S,J,X,Y,Z,hs,hm,hj,sub,hy,hz,ey,ez,
    hx.trans (Nat.mul_le_mul_right _ hr),?_⟩
  have ha : 0 < a := by have := bd.ha; omega
  have hinc : 4*((a:ℝ)^12*4^k) ≤ (2:ℝ)^(51*k) := by exact_mod_cast hA
  exact hh.trans (mul_le_mul_of_nonneg_right hinc
    (nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ (X.card:ℝ)^3).trans hh)
      (by positivity)))

/-- Every sufficiently large induced subcoloring of a putative separating
    example must pass the inverse test in both colors. -/
theorem necessary_for_jump {α : ℝ} (ha : 0 < α) (hu : α < 1/2)
    (h : ¬ ((fun n => (Hypergraph.balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
      (fun n => (Hypergraph.balancedColoringThreshold n 3 0 : ℝ)))) (A K : ℕ) :
    ∃ k n : ℕ, K ≤ k ∧ 2^(A*k^2) ≤ n ∧ ∃ c : Finset (Fin n) → Bool,
      ∀ (m : ℕ) (e : Fin m ↪ Fin n) (b : Bool), 2^(90*k^2) ≤ m →
        Biased (fun E => c (E.map e)) b k := by
  obtain ⟨k,n,hk,hn,c,hc⟩ := far_from_quadratic ha hu h A (K+2)
  exact ⟨k,n,by omega,hn,c,fun m e b hm => inverse (by omega) hm (hc m e b)⟩

end Link161

#print axioms Link161.clique_or_obstruction
#print axioms Link161.inverse
#print axioms Link161.necessary_for_jump

/-! ## Two simultaneous conditions on every large restriction -/

open Finset Mubayi.Ramsey Asymptotics Filter
namespace Link161

/-- The two restrictions must hold throughout one and the same coloring,
    with independent choices of the color, vertex subset and loss parameter. -/
theorem hereditary {α : ℝ} (ha : 0 < α) (hu : α < 1/2)
    (h : ¬ ((fun n => (Hypergraph.balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
      (fun n => (Hypergraph.balancedColoringThreshold n 3 0 : ℝ)))) (A K : ℕ) :
    ∃ k n : ℕ, K ≤ k ∧ 2 ≤ k ∧ 2^(A*k^2) ≤ n ∧ ∃ c : Finset (Fin n) → Bool,
      ∀ (m : ℕ) (e : Fin m ↪ Fin n) (b : Bool), 2^(90*k^2) ≤ m →
       let g := fun E : Finset (Fin m) => c (E.map e)
       Biased g b k ∧
       ∀ D : ℕ, 2 ≤ D →
         ∃ r : ℕ, 0 < r ∧ r < k ∧
          m^(2*k) ≤ ((16*D^k)^(4*k))^r * moment g b r (2*k-r) ∧
          (16*D^k)^k * live g b (D^k) r (2*k-r) < moment g b r (2*k-r) := by
  obtain ⟨k,n,hk,hn,c,hc⟩ := far_from_quadratic ha hu h A (K+2)
  refine ⟨k,n,by omega,by omega,hn,c,fun m e b hm => ?_⟩
  have hm' : 2 ≤ m := by
    have hp : 0 < k := by omega
    exact (show 2 ≤ 2^(90*k^2) by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ 90*k^2 from Nat.succ_le_of_lt (by positivity))).trans hm
  exact ⟨inverse (by omega) hm (hc m e b),
    fun D hd => concentration (budget_ok (by omega) hd) hm' (hc m e b)⟩

end Link161

#print axioms Link161.hereditary

/-! ## Detecting a clique at a sufficiently fine resolution -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Link161
variable {n k D : ℕ} {c : Finset (Fin n) → Bool} {b : Bool}

/-- At resolution D^k ≥ n², a single jointly extendible clique contributes
    enough passing weight to contradict concentration on its layer. -/
theorem exclusion_of_concentration (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hd : 2 ≤ D) (hD : n^2 ≤ D^k)
    (h : ∃ r : ℕ, 0 < r ∧ r < k ∧
      n^(2*k) ≤ ((16*D^k)^(4*k))^r * moment c b r (2*k-r) ∧
      (16*D^k)^k * live c b (D^k) r (2*k-r) < moment c b r (2*k-r)) :
    ∀ T : Finset (Fin n), T.card = k+1 → ¬Mono 3 c b T := by
  intro T ht hm
  obtain ⟨r,_,hr,_,hl⟩ := h
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show r ≤ T.card by omega)
  have hmem : S ∈ layer c b r :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,
      fun E hE => hm E (hE.trans hS)⟩
  have htwo : 1 < (T \ S).card := by rw [card_sdiff_of_subset hS]; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp htwo
  have ext : T \ S ⊆ U c b S := by
    intro v hv
    obtain ⟨hvt,hvs⟩ := mem_sdiff.mp hv
    exact mem_filter.mpr ⟨mem_univ _,hvs,fun E hE => hm E (hE.trans (insert_subset hvt hS))⟩
  have hpair : 0 < (Q c b S S).card := by
    refine card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨ext hx,ext hy⟩,?_⟩⟩
    intro w hw
    have hwx : w ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hw)
    have hwy : w ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ hw)
    exact ⟨hxy,hm _ (insert_subset (hS hw) (insert_subset (mem_sdiff.mp hx).1
      (singleton_subset_iff.mpr (mem_sdiff.mp hy).1)))
      (card_eq_three.mpr ⟨w,x,y,hwx,hwy,hxy,rfl⟩)⟩
  have cap (V : Finset (Fin n)) : (U c b V).card ≤ n := by
    simpa using (U c b V).card_le_univ
  have pass : (U c b S).card^2 ≤ D^k * (Q c b S S).card :=
    ((Nat.pow_le_pow_left (cap S) _).trans hD).trans (Nat.le_mul_of_pos_right _ hpair)
  have pos : 0 < live c b (D^k) r (2*k-r) := by
    unfold live
    refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    rw [if_pos pass]
    exact pow_pos (card_pos.mpr ⟨x,ext hx⟩) _
  have scale : n^2 ≤ 16*D^k :=
    hD.trans ((show D^k ≤ 2*D^k by omega).trans (budget_ok hk hd).big)
  apply hl.not_ge
  calc
    _ ≤ ∑ _V ∈ layer c b r, n^(2*k-r) :=
      sum_le_sum fun V _ => Nat.pow_le_pow_left (cap V) _
    _ ≤ n^r * n^(2*k-r) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (layer_card c b r)
    _ ≤ n^(2*k) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (16*D^k)^k := by rw [pow_mul]; exact Nat.pow_le_pow_left scale _
    _ ≤ _ := Nat.le_mul_of_pos_right _ pos

end Link161

/-! ## Quantifier order and the endpoint -/

open Finset Mubayi.Ramsey Asymptotics Filter
namespace Link161
variable {n k D : ℕ} {c : Finset (Fin n) → Bool} {b : Bool}

/-- The weighted test at one specified resolution. -/
def Concentrated (c : Finset (Fin n) → Bool) (b : Bool) (k D : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r < k ∧
    n^(2*k) ≤ ((16*D^k)^(4*k))^r * moment c b r (2*k-r) ∧
    (16*D^k)^k * live c b (D^k) r (2*k-r) < moment c b r (2*k-r)

/-- One sufficiently fine test is equivalent to excluding a (k+1)-set. -/
theorem concentrated_iff (hk : 2 ≤ k) (hn : 2 ≤ n) (hd : 2 ≤ D) (hD : n^2 ≤ D^k) :
    Concentrated c b k D ↔ ∀ T : Finset (Fin n), T.card = k+1 → ¬Mono 3 c b T :=
  ⟨exclusion_of_concentration hk hn hd hD, concentration_succ (budget_ok hk hd) hn⟩

theorem all_tests_iff (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (∀ D : ℕ, 2 ≤ D → Concentrated c b k D) ↔
      ∀ T : Finset (Fin n), T.card = k+1 → ¬Mono 3 c b T := by
  constructor
  · intro h
    exact (concentrated_iff hk hn hn (Nat.pow_le_pow_right (by omega) hk)).mp (h n hn)
  · intro h D hd
    exact concentration_succ (budget_ok hk hd) hn h

/-- The full family of tests detects a jump. The loss parameter is
    universal inside the existential quantifier for the coloring. -/
theorem jump_iff_tests {α : ℝ} (ha : 0 < α) (hu : α < 1/2) :
    (¬ ((fun n => (Hypergraph.balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
      (fun n => (Hypergraph.balancedColoringThreshold n 3 0 : ℝ)))) ↔
    ∀ A K : ℕ, ∃ k n : ℕ, K ≤ k ∧ 2 ≤ k ∧ 2 ≤ n ∧ 2^(A*k^2) ≤ n ∧
      ∃ c : Finset (Fin n) → Bool, ∀ b : Bool, ∀ D : ℕ, 2 ≤ D → Concentrated c b k D := by
  constructor
  · intro h A K
    obtain ⟨k,n,hk,hn,c,hc⟩ := far_from_quadratic ha hu h (A+1) (K+2)
    have hn' : 2 ≤ n := by
      have hp : 0 < k := by omega
      exact (show 2 ≤ 2^((A+1)*k^2) by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 1 ≤ (A+1)*k^2 from Nat.succ_le_of_lt (by positivity))).trans hn
    refine ⟨k,n,by omega,by omega,hn',(Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right _ (Nat.le_succ A))).trans hn,c,fun b D hd => ?_⟩
    apply concentration (budget_ok (by omega) hd) hn'
    simpa using hc n (Function.Embedding.refl _) b
  · intro h ht
    obtain ⟨A,_,hA⟩ := Multiplicity161.quadratic_iff_cubic.mpr
      ((Multiplicity161.triple_endpoint ha hu).mp ht)
    obtain ⟨k,n,_,hk,hn,hs,c,hc⟩ := h (4*A) 2
    have bound : 2^(A*(k+1)^2) ≤ n := by
      apply le_trans _ hs
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      calc
        _ ≤ A*(2*k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 4*A*k^2 := by ring
    let e : Fin (2^(A*(k+1)^2)) ↪ Fin n := Fin.castLEEmb bound
    obtain ⟨S,hsz,b,hm⟩ := hA (k+1) (by omega) (fun E => c (E.map e))
    apply (all_tests_iff hk hn).mp (hc b) (S.map e) (by rw [card_map,hsz])
    intro E he h3
    obtain ⟨T,ht',rfl⟩ := subset_map_iff.mp he
    exact hm T ht' (by simpa using h3)

end Link161

#print axioms Link161.concentrated_iff
#print axioms Link161.all_tests_iff
#print axioms Link161.jump_iff_tests
