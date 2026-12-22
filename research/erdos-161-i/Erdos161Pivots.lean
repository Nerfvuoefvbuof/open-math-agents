/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Both colors in the same links
@Nerfvuoefvbuof with Codex

Partial result. The proof extracts one set on which every vertex link
has both colors of large clique on every sufficiently large subset.
It does not force an unrestricted monochromatic clique of triples.
See Pivots.md for the hypotheses and numerical consequences.
-/
import Erdos161Structure

/-! ## Links and obligations from previously chosen vertices -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical
namespace Pivot161
abbrev SetV (n : ℕ) := Finset (Fin n)
abbrev Item (n : ℕ) := Fin n × Bool
abbrev Past (n : ℕ) := Finset (Item n)
variable {n : ℕ}

def Fan (c : Col n) (x : Fin n) (b : Bool) (T : SetV n) : Prop :=
  ∀ y ∈ T, ∀ z ∈ T, y ≠ z → c {x,y,z} = b

noncomputable def rank (c : Col n) (S : SetV n) (p : Item n) : ℕ :=
  (S.powerset.filter (Fan c p.1 (!p.2))).sup Finset.card

noncomputable def nb (c : Col n) (S : SetV n) (p : Item n) (x : Fin n) : SetV n :=
  S.filter fun y => y ≠ x ∧ c {p.1,x,y} ≠ p.2

def Pack (c : Col n) (S : SetV n) (P : Past n) (b : Bool) (A : SetV n) : Prop :=
  A ⊆ S ∧ Mono 3 c b A ∧ ∀ p ∈ P, Fan c p.1 p.2 A

def Goal (c : Col n) (S : SetV n) (P : Past n) (m : ℕ) : Prop :=
  ∃ A B : SetV n, Pack c S P false A ∧ Pack c S P true B ∧ m ≤ A.card+B.card

def Rich (c : Col n) (S : SetV n) (r D : ℕ) : Prop :=
  ∀ x ∈ S, ∀ T ⊆ S.erase x, S.card ≤ D*T.card → ∀ b : Bool,
    ∃ U ⊆ T, r ≤ U.card ∧ Fan c x b U

end Pivot161

/-! ## A clique number that drops on a bad neighborhood -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical
namespace Pivot161
variable {n : ℕ} {c : Col n} {S T : SetV n} {p : Item n}
  {P : Past n} {x : Fin n}

lemma rank_witness (c : Col n) (S : SetV n) (p : Item n) :
    ∃ U ⊆ S, Fan c p.1 (!p.2) U ∧ U.card = rank c S p := by
  let F := S.powerset.filter (Fan c p.1 (!p.2))
  have hn : F.Nonempty := ⟨∅,by simp [F,Fan]⟩
  obtain ⟨U,hu,hm⟩ := F.exists_max_image Finset.card hn
  obtain ⟨hs,hf⟩ := mem_filter.mp hu
  exact ⟨U,mem_powerset.mp hs,hf,Nat.le_antisymm (le_sup (f := Finset.card) hu) (Finset.sup_le hm)⟩

lemma rank_ge (ht : T ⊆ S) (hf : Fan c p.1 (!p.2) T) : T.card ≤ rank c S p :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr ht,hf⟩)

lemma rank_shrink (ht : T ⊆ S) (c : Col n) (p : Item n) : rank c T p ≤ rank c S p := by
  obtain ⟨U,hu,hf,he⟩ := rank_witness c T p
  rw [← he]
  exact rank_ge (hu.trans ht) hf

lemma rank_drop (hx : x ∈ S) (c : Col n) (p : Item n) :
    rank c (nb c S p x) p < rank c S p := by
  obtain ⟨U,hu,hf,he⟩ := rank_witness c (nb c S p x) p
  have hne : x ∉ U := fun h => (mem_filter.mp (hu h)).2.1 rfl
  have hi : Fan c p.1 (!p.2) (insert x U) := by
    have heq (z) (hz : z ∈ U) : c {p.1,x,z} = !p.2 := by
      have h := (mem_filter.mp (hu hz)).2.2
      cases hh : p.2 <;> cases hv : c {p.1,x,z} <;> simp_all only [Bool.not_true,Bool.not_false]
    intro y hy0 z hz0 h
    rcases mem_insert.mp hy0 with rfl|hy <;> rcases mem_insert.mp hz0 with rfl|hz
    · exact (h rfl).elim
    · exact heq _ hz
    · rw [show ({p.1,y,z} : SetV n) = {p.1,z,y} by ext; simp; tauto]
      exact heq _ hy
    · exact hf y hy z hz h
  have le := rank_ge (insert_subset hx (hu.trans (filter_subset _ _))) hi
  rw [card_insert_of_notMem hne,he] at le
  exact le

lemma decrease (hp : p ∈ P) (hx : x ∈ S) (c : Col n) :
    ∑ q ∈ P, rank c (nb c S p x) q < ∑ q ∈ P, rank c S q := by
  exact sum_lt_sum (fun q _ => rank_shrink (filter_subset _ _) c q)
    ⟨p,hp,rank_drop hx c p⟩

lemma increase {r : ℕ} (hp : rank c T p < r) (ht : T ⊆ S) (P : Past n) :
    ∑ q ∈ insert p P, rank c T q < r + ∑ q ∈ P, rank c S q := by
  have hm : ∑ q ∈ P, rank c T q ≤ ∑ q ∈ P, rank c S q :=
    sum_le_sum (fun q _ => rank_shrink ht c q)
  by_cases h : p ∈ P
  · rw [insert_eq_of_mem h]
    omega
  · rw [sum_insert h]
    exact Nat.add_lt_add_of_lt_of_le hp hm

end Pivot161

/-! ## Returning a pivot to its own color class -/

open Finset Transfer161 Mubayi.Ramsey

namespace Pivot161

variable {n m : ℕ} {c : Col n} {S T : SetV n}
  {x : Fin n} {b : Bool} {P : Past n}

lemma Goal.mono (ht : T ⊆ S) (h : Goal c T P m) : Goal c S P m := by
  obtain ⟨A, B, ha, hb, hsz⟩ := h
  exact ⟨A, B, ⟨ha.1.trans ht, ha.2⟩, ⟨hb.1.trans ht, hb.2⟩, hsz⟩

private lemma Pack.forget_head {A : SetV n} {d : Bool}
    (ht : T ⊆ S.erase x) (ha : Pack c T (insert (x,b) P) d A) :
    Pack c S P d A :=
  ⟨(ha.1.trans ht).trans (erase_subset ..), ha.2.1,
    fun p hp => ha.2.2 p (mem_insert_of_mem hp)⟩

private lemma Pack.use_head {A : SetV n}
    (hx : x ∈ S) (ht : T ⊆ S.erase x)
    (hg : ∀ p ∈ P, ∀ y ∈ T, c {p.1,x,y} = p.2)
    (ha : Pack c T (insert (x,b) P) b A) :
    Pack c S P b (insert x A) ∧ (insert x A).card = A.card + 1 := by
  have hxa : x ∉ A := fun h => notMem_erase x S (ht (ha.1 h))
  have old := ha.forget_head ht
  refine ⟨⟨insert_subset hx old.1, ?_, ?_⟩, card_insert_of_notMem hxa⟩
  · intro e he hcard
    by_cases hxe : x ∈ e
    · have sub : e.erase x ⊆ A := by
        intro y hy
        obtain ⟨hne, hmem⟩ := mem_erase.mp hy
        exact (mem_insert.mp (he hmem)).resolve_left hne
      have h2 : (e.erase x).card = 2 := by rw [card_erase_of_mem hxe, hcard]
      obtain ⟨y, z, hyz, eq⟩ := card_eq_two.mp h2
      rw [eq] at sub
      rw [← insert_erase hxe, eq]
      exact ha.2.2 (x,b) (mem_insert_self ..) y (sub (by simp)) z (sub (by simp)) hyz
    · apply ha.2.1 e _ hcard
      intro y hy
      exact (mem_insert.mp (he hy)).resolve_left (fun h => hxe (h ▸ hy))
  · intro p hp y hy z hz hne
    rcases mem_insert.mp hy with rfl | hya
    · exact hg p hp z (ha.1 ((mem_insert.mp hz).resolve_left (Ne.symm hne)))
    rcases mem_insert.mp hz with rfl | hza
    · rw [pair_comm y z]
      exact hg p hp y (ha.1 hya)
    exact old.2.2 p hp y hya z hza hne

lemma Goal.add (hx : x ∈ S) (ht : T ⊆ S.erase x)
    (hg : ∀ p ∈ P, ∀ y ∈ T, c {p.1,x,y} = p.2)
    (h : Goal c T (insert (x,b) P) m) : Goal c S P (m+1) := by
  obtain ⟨A, B, ha, hb, hsz⟩ := h
  cases b
  · obtain ⟨pa, ca⟩ := ha.use_head hx ht hg
    exact ⟨insert x A, B, pa, hb.forget_head ht, by omega⟩
  · obtain ⟨pb, cb⟩ := hb.use_head hx ht hg
    exact ⟨A, insert x B, ha.forget_head ht, pb, by omega⟩

end Pivot161

/-! ## Retaining enough candidates compatible with all old pivots -/

open Finset Transfer161
open scoped Classical
namespace Pivot161
variable {n K D : ℕ} {c : Col n} {S T : SetV n} {x : Fin n} {P : Past n}

def factor (K D : ℕ) := 2*K*D

lemma clean (hk : 0 < K) (hp : P.card ≤ K) (ht : T ⊆ S.erase x)
    (hsize : S.card ≤ D*T.card)
    (hs : ∀ p ∈ P, factor K D * (nb c S p x).card ≤ S.card) :
    ∃ U ⊆ T, S.card ≤ factor K D * U.card ∧
      ∀ p ∈ P, ∀ y ∈ U, c {p.1,x,y} = p.2 := by
  let Q := factor K D
  let E := P.biUnion fun p => nb c S p x
  have hcost : Q*E.card ≤ K*S.card := by
    calc
      _ ≤ Q * ∑ p ∈ P, (nb c S p x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, Q * (nb c S p x).card := mul_sum ..
      _ ≤ ∑ _p ∈ P, S.card := sum_le_sum hs
      _ = P.card * S.card := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  have hc : S.card ≤ Q * (T \ E).card := by
    have hv : T ⊆ (T \ E) ∪ E := by
      intro y hy
      by_cases h : y ∈ E
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
    have h1 : 2*K*S.card ≤ Q * ((T \ E).card + E.card) := calc
      _ ≤ 2*K*(D*T.card) := Nat.mul_le_mul_left _ hsize
      _ = Q*T.card := by unfold Q factor; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_card hv).trans (card_union_le _ _))
    rw [mul_add,mul_assoc] at h1
    have := Nat.le_mul_of_pos_left S.card hk
    omega
  refine ⟨T \ E,sdiff_subset,hc,?_⟩
  intro p h y hy
  obtain ⟨hty,hny⟩ := mem_sdiff.mp hy
  obtain ⟨hne,hys⟩ := mem_erase.mp (ht hty)
  by_contra hne'
  exact hny (mem_biUnion.mpr ⟨p,h,mem_filter.mpr ⟨hys,hne,hne'⟩⟩)

end Pivot161

/-! ## A common set for both colors -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical
namespace Pivot161
variable {n K D r N j m : ℕ} {c : Col n} {S : SetV n} {P : Past n}

lemma empty_goal (c : Col n) (S : SetV n) (P : Past n) : Goal c S P 0 := by
  have h (b) : Pack c S P b ∅ := by
    refine ⟨empty_subset _,?_,fun p _ => by simp [Fan]⟩
    intro E he h3
    rw [subset_empty.mp he,card_empty] at h3
    omega
  exact ⟨∅,∅,h _,h _,Nat.zero_le _⟩

lemma room (hq : 0 < factor K D) {T : SetV n}
    (hs : N * (factor K D)^(j+1) ≤ S.card)
    (ht : S.card ≤ factor K D * T.card) :
    N * (factor K D)^j ≤ T.card := by
  rw [pow_succ,← mul_assoc,mul_comm _ (factor K D)] at hs
  exact Nat.le_of_mul_le_mul_left (hs.trans ht) hq

/-- A dense set of bad neighbors spends one unit of a previous pivot's
    rank. A new pivot costs at most r units including the move itself. -/
theorem search (hk : 0 < K) (hd : 0 < D) (hr : 0 < r)
    (h : ∀ U : SetV n, N ≤ U.card → ¬ Rich c U r D)
    (hp : m + P.card ≤ K) (hs : N * (factor K D)^j ≤ S.card)
    (hj : m*r + ∑ p ∈ P, rank c S p ≤ j) : Goal c S P m := by
  induction j generalizing m S P with
  | zero =>
    have hm : m = 0 := by
      have : m ≤ m*r := Nat.le_mul_of_pos_right _ hr
      omega
    rw [hm]
    exact empty_goal ..
  | succ j ih =>
    cases m with
    | zero => exact empty_goal ..
    | succ m =>
      have hq : 0 < factor K D := by unfold factor; positivity
      have hn := (Nat.le_mul_of_pos_right N (show 0 < factor K D^(j+1) by positivity)).trans hs
      have fail := h S hn
      unfold Rich at fail
      push Not at fail
      obtain ⟨x,hx,T,ht,htsize,b,hpoor⟩ := fail
      by_cases dense : ∃ p ∈ P, S.card < factor K D * (nb c S p x).card
      · obtain ⟨p,hp',hbig⟩ := dense
        have dec := decrease hp' hx c
        exact Goal.mono (T := nb c S p x) (filter_subset _ _) (ih (S := nb c S p x) hp (room hq hs hbig.le) (by omega))
      · push Not at dense
        obtain ⟨U,hu,hus,hg⟩ := clean hk (by omega) ht htsize dense
        have hub : U ⊆ S.erase x := hu.trans ht
        have hsmall : rank c U (x,!b) < r := by
          obtain ⟨A,ha,hf,he⟩ := rank_witness c U (x,!b)
          simp only [Bool.not_not] at hf
          by_contra! hl
          exact hpoor A (ha.trans hu) (hl.trans he.ge) hf
        have inc := increase hsmall (hub.trans (erase_subset ..)) P
        have hp' : m + (insert (x,!b) P).card ≤ K := by
          have hh := card_insert_le (x,!b) P
          omega
        rw [Nat.succ_mul] at hj
        exact Goal.add hx hub hg (ih hp' (room hq hs hus) (by omega))

/-- In an avoiding coloring there is one set on which every large
    restriction of every vertex link contains both colors of r-clique. -/
theorem common_links {k : ℕ} (hk : 0 < k) (hd : 0 < D) (hr : 0 < r)
    (hn : N * (4*k*D)^(2*k*r) ≤ n)
    (avoid : ∀ b T, Mono 3 c b T → T.card < k) :
    ∃ U : SetV n, N ≤ U.card ∧ Rich c U r D := by
  by_contra! h
  have hs : N * (factor (2*k) D)^(2*k*r) ≤ (univ : SetV n).card := by
    rw [card_univ,Fintype.card_fin,show factor (2*k) D = 4*k*D by unfold factor; ring]
    exact hn
  obtain ⟨A,B,ha,hb,hv⟩ := search (K := 2*k) (m := 2*k) (P := ∅)
    (by positivity) hd hr h (by simp) hs (by simp)
  have := avoid false A ha.2.1
  have := avoid true B hb.2.1
  omega

end Pivot161
#print axioms Pivot161.search
#print axioms Pivot161.common_links

/-! ## Almost all pairs support both colors from both endpoints -/

open Finset Transfer161
open scoped Classical

namespace Pivot161

variable {n r D : ℕ} {c : Col n} {S : SetV n} {x : Fin n}

def Supported (c : Col n) (S : SetV n) (r : ℕ) (x y : Fin n) : Prop :=
  ∀ b : Bool, ∃ U ⊆ S.erase x, y ∈ U ∧ r ≤ U.card ∧ Fan c x b U

/-- For a fixed pivot, the vertices missed by all large fans of one color
cannot themselves contain a large fan of that color. -/
lemma Rich.unsupported (h : Rich c S r D) (hr : 0 < r) (hx : x ∈ S) :
    D * ((S.erase x).filter fun y => ¬ Supported c S r x y).card < 2 * S.card := by
  let bad (b : Bool) := (S.erase x).filter fun y =>
    ¬ ∃ U ⊆ S.erase x, y ∈ U ∧ r ≤ U.card ∧ Fan c x b U
  have small (b : Bool) : D * (bad b).card < S.card := by
    by_contra! hsize
    have sub : bad b ⊆ S.erase x := filter_subset _ _
    obtain ⟨U, hu, hcard, hfan⟩ := h x hx (bad b) sub hsize b
    obtain ⟨y, hy⟩ := card_pos.mp (hr.trans_le hcard)
    exact (mem_filter.mp (hu hy)).2 ⟨U, hu.trans sub, hy, hcard, hfan⟩
  have cover : ((S.erase x).filter fun y => ¬ Supported c S r x y) ⊆ bad false ∪ bad true := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    obtain ⟨b, hb⟩ := not_forall.mp hn
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, hb⟩)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left D
    ((card_le_card cover).trans (card_union_le _ _))) ?_
  rw [mul_add, two_mul]
  exact Nat.add_lt_add (small false) (small true)

/-- Count ordered pairs of distinct vertices that fail in at least one direction. -/
theorem Rich.unsupported_both (h : Rich c S r D) (hr : 0 < r) (hs : S.Nonempty) :
    D * (∑ x ∈ S, ((S.erase x).filter fun y =>
      ¬ (Supported c S r x y ∧ Supported c S r y x)).card) < 4 * S.card^2 := by
  let out (x : Fin n) := (S.erase x).filter fun y => ¬ Supported c S r x y
  let inc (x : Fin n) := (S.erase x).filter fun y => ¬ Supported c S r y x
  have swap : (∑ x ∈ S, (inc x).card) = ∑ x ∈ S, (out x).card := by
    let E (x y : Fin n) := x ≠ y ∧ ¬ Supported c S r x y
    have hi (x : Fin n) : inc x = S.filter fun y => E y x := by
      ext y
      simp only [inc, E, mem_filter, mem_erase]
      tauto
    have ho (x : Fin n) : out x = S.filter fun y => E x y := by
      ext y
      simp only [out, E, mem_filter, mem_erase, ne_comm (a := y) (b := x)]
      tauto
    simp_rw [hi, ho, card_filter]
    exact sum_comm
  have one : D * (∑ x ∈ S, (out x).card) < 2 * S.card^2 := by
    rw [mul_sum]
    refine lt_of_lt_of_eq (sum_lt_sum_of_nonempty hs
      (fun x hx => h.unsupported hr hx)) ?_
    rw [sum_const, smul_eq_mul, sq]
    ac_rfl
  have row (x : Fin n) (_ : x ∈ S) :
      ((S.erase x).filter fun y =>
        ¬ (Supported c S r x y ∧ Supported c S r y x)).card ≤
          (out x).card + (inc x).card := by
    refine (card_le_card ?_).trans (card_union_le (out x) (inc x))
    intro y hy
    simp only [out, inc, mem_union, mem_filter] at hy ⊢
    tauto
  refine lt_of_le_of_lt (Nat.mul_le_mul_left D (sum_le_sum row)) ?_
  rw [sum_add_distrib, swap, mul_add]
  omega

end Pivot161

#print axioms Pivot161.Rich.unsupported
#print axioms Pivot161.Rich.unsupported_both
