/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Simultaneous local obstructions for arbitrary triple colorings
@Nerfvuoefvbuof with Codex

Partial result. Both the fixed and variable position estimates hold
for every coloring. Ruling out these obstructions in general remains open.
See Local.md for the interpretation and assumptions.
-/
import Erdos161Structure

/-! ## Local counts with the other entries fixed -/

open Finset Transfer161
open scoped Classical
namespace Local161
variable {n t : ℕ}

abbrev Family (n t : ℕ) := Finset (Ω n t)
abbrev Edge (t : ℕ) := Finset (Fin t)

def outside (e : Edge t) (x : Ω n t) : {i // i ∉ e} → Fin n := fun i => x i.val

noncomputable def fiber (A : Family n t) (e : Edge t) (x : Ω n t) : ℕ :=
  (A.filter fun y => outside e y = outside e x).card

lemma count_by_outside (A : Family n t) (e : Edge t) :
    A.card = ∑ u : ({i // i ∉ e} → Fin n), (A.filter fun y => outside e y = u).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  simp

/-- On a uniformly sampled tuple from A, the local ratio of U to A
    exceeds p/q on at most q |U| / p of the tuples. -/
lemma tails (A U : Family n t) (e : Edge t) (p q : ℕ) :
    p * (A.filter fun x => p * fiber A e x < q * fiber U e x).card ≤ q * U.card := by
  rw [count_by_outside _ e, count_by_outside U e, mul_sum, mul_sum]
  apply sum_le_sum
  intro u _
  by_cases h : p * (A.filter fun y => outside e y = u).card <
      q * (U.filter fun y => outside e y = u).card
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) h.le
    exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  · have empty : ((A.filter fun x => p * fiber A e x < q * fiber U e x).filter
        fun y => outside e y = u) = ∅ := by
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨⟨_,hx⟩,hu⟩
      unfold fiber at hx
      rw [hu] at hx
      exact h hx
    simp [empty]

noncomputable def keep (W : Family n t) (c : Col n) (b : Bool) (F : Pattern t) : Family n t :=
  W.filter fun x => ∀ e ∈ F, OK c b x e

def singles (F : Pattern t) (e : Edge t) : Pattern t := F.filter fun u => (u ∩ e).card ≤ 1

def remote (F : Pattern t) (e : Edge t) : Pattern t :=
  F ∩ ((univ : Edge t) \ e).powersetCard 3

end Local161

/-! ## The number of constraints using a pair of positions -/

open Finset Transfer161
open scoped Classical

namespace Local161

/-- A triple meeting e at least twice can be specified by a pair of e
    and a single remaining vertex. -/
lemma single_drop {t : ℕ} {F : Pattern t} {e : Edge t}
    (hf : F ⊆ univ.powersetCard 3) (he : e.card = 3) :
    F.card ≤ (singles F e).card + 3*t := by
  let star (p : Edge t) : Pattern t :=
    (univ : Edge t).image fun v => insert v p
  have size (p : Edge t) : (star p).card ≤ t := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
  have cover : F ⊆ singles F e ∪ (e.powersetCard 2).biUnion star := by
    intro a ha
    by_cases h : (a ∩ e).card ≤ 1
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha,h⟩))
    obtain ⟨p,hp,hp2⟩ := exists_subset_card_eq (show 2 ≤ (a ∩ e).card by omega)
    have hpa : p ⊆ a := hp.trans inter_subset_left
    have hpe : p ⊆ e := hp.trans inter_subset_right
    have ha3 := (mem_powersetCard.mp (hf ha)).2
    have lone : (a \ p).card = 1 := by
      rw [card_sdiff_of_subset hpa, ha3, hp2]
    obtain ⟨v,hv⟩ := card_eq_one.mp lone
    obtain ⟨hva,hvp⟩ := mem_sdiff.mp (show v ∈ a \ p by rw [hv]; simp)
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨p,mem_powersetCard.mpr ⟨hpe,hp2⟩,?_⟩))
    refine mem_image.mpr ⟨v,mem_univ _,eq_of_subset_of_card_le (insert_subset hva hpa) ?_⟩
    rw [card_insert_of_notMem hvp, hp2, ha3]
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  calc
    ((e.powersetCard 2).biUnion star).card ≤
        ∑ p ∈ e.powersetCard 2, (star p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ e.powersetCard 2, t := sum_le_sum fun p _ => size p
    _ = 3*t := by
      rw [sum_const, smul_eq_mul, card_powersetCard, he]
      rfl

end Local161

/-! ## Local estimates by counting fibers -/

open Finset Transfer161
open scoped Classical
namespace Local161
variable {n t : ℕ}

def Strong (W : Family n t) (c : Col n) (b : Bool) (F : Pattern t) (B R : ℕ)
    (x : Ω n t) (e : Edge t) : Prop :=
  let A := keep W c b F
  ¬ OK c b x e ∧
  B * fiber (keep W c b (insert e F)) e x ≤ 16 * fiber A e x ∧
  fiber (keep W c b (singles F e)) e x ≤ 16 * B^(3*t) * fiber A e x ∧
  fiber (keep W c b (remote F e)) e x ≤ 16 * R^3 * fiber A e x

/-- Each of the four ways a tuple can fail the test accounts for at
    most one sixteenth of the tuples satisfying the current constraints. -/
lemma strong_bound {n t B R : ℕ} {W : Family n t} {c : Col n} {b : Bool} {F : Pattern t}
    {e : Edge t} (hB : 16 ≤ B) (hR : 0 < R)
    (h₁ : B * (keep W c b (insert e F)).card ≤ (keep W c b F).card)
    (h₂ : (keep W c b (singles F e)).card ≤ B^(3*t) * (keep W c b F).card)
    (h₃ : (keep W c b (remote F e)).card ≤ R^3 * (keep W c b F).card) :
    4 * ((keep W c b F).filter fun x => ¬ Strong W c b F B R x e).card ≤
      (keep W c b F).card := by
  let A := keep W c b F
  let P := keep W c b (insert e F)
  let U := keep W c b (singles F e)
  let V := keep W c b (remote F e)
  let E := A.filter fun x => 16 * fiber A e x < B * fiber P e x
  let H := A.filter fun x => 16 * B^(3*t) * fiber A e x < fiber U e x
  let K := A.filter fun x => 16 * R^3 * fiber A e x < fiber V e x
  have hp : 16 * P.card ≤ A.card := (Nat.mul_le_mul_right _ hB).trans h₁
  have he : 16 * E.card ≤ A.card := (tails A P e 16 B).trans h₁
  have bound (Z : Family n t) (j : ℕ) (hj : 0 < j) (hz : Z.card ≤ j * A.card) :
      16 * (A.filter fun x => 16 * j * fiber A e x < fiber Z e x).card ≤ A.card := by
    have h := tails A Z e (16 * j) 1
    simp only [one_mul] at h
    apply Nat.le_of_mul_le_mul_left _ hj
    rw [mul_left_comm j, ← mul_assoc]
    exact h.trans hz
  have hh : 16 * H.card ≤ A.card := bound U (B^(3*t)) (by positivity) h₂
  have hk : 16 * K.card ≤ A.card := bound V (R^3) (by positivity) h₃
  let bad := A.filter fun x => ¬ Strong W c b F B R x e
  have cover : bad ⊆ P ∪ E ∪ H ∪ K := by
    intro x hx
    obtain ⟨ha,hnot⟩ := mem_filter.mp hx
    by_contra hno
    simp only [mem_union,not_or] at hno
    apply hnot
    refine ⟨?_,le_of_not_gt ?_,le_of_not_gt ?_,le_of_not_gt ?_⟩
    · intro hx
      obtain ⟨hw,hf⟩ := mem_filter.mp ha
      refine hno.1.1.1 (mem_filter.mpr ⟨hw,?_⟩)
      intro u hu
      rcases mem_insert.mp hu with h | h
      · exact h.symm ▸ hx
      · exact hf u h
    · exact fun h => hno.1.1.2 (mem_filter.mpr ⟨ha,h⟩)
    · exact fun h => hno.1.2 (mem_filter.mpr ⟨ha,h⟩)
    · exact fun h => hno.2 (mem_filter.mpr ⟨ha,h⟩)
  have hcard := card_le_card cover
  have hpe := card_union_le P E
  have hpeh := card_union_le (P ∪ E) H
  have hpehk := card_union_le (P ∪ E ∪ H) K
  change 4 * bad.card ≤ A.card
  omega

end Local161

/-! ## Many tests on the same tuple -/

open Finset
open scoped Classical

namespace Local161

/-- If each test fails on at most a quarter of the inputs, at least half of
the inputs pass at least half of the tests. -/
lemma frequent {α β : Type} (A : Finset α) (M : Finset β) (P : α → β → Prop)
    (h : ∀ e ∈ M, 4 * (A.filter fun x => ¬ P x e).card ≤ A.card) :
    A.card ≤ 2 * (A.filter fun x => M.card ≤ 2 * (M.filter fun e => P x e).card).card := by
  rcases M.eq_empty_or_nonempty with rfl | hm
  · simp
    omega
  let G (x : α) := M.card ≤ 2 * (M.filter fun e => P x e).card
  let bad (x : α) := (M.filter fun e => ¬ P x e).card
  have swap : (∑ x ∈ A, bad x) = ∑ e ∈ M, (A.filter fun x => ¬ P x e).card := by
    have eq := sum_comm (s := A) (t := M) (f := fun x e => if ¬ P x e then 1 else (0 : ℕ))
    simpa only [sum_boole, Nat.cast_id, bad] using eq
  have upper : 4 * (∑ x ∈ A, bad x) ≤ M.card * A.card := by
    rw [swap, mul_sum]
    simpa using sum_le_sum h
  have row (x : α) (_ : x ∈ A) :
      M.card ≤ 2 * bad x + M.card * (if G x then 1 else 0) := by
    by_cases hx : G x
    · simp [hx]
    · rw [if_neg hx, mul_zero, add_zero]
      have eq := card_filter_add_card_filter_not (s := M) (fun e => P x e)
      unfold G at hx
      unfold bad
      omega
  have lower := sum_le_sum row
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole,
    Nat.cast_id] at lower
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hm)
  change M.card * A.card ≤ M.card * (2 * (A.filter fun x => G x).card)
  rw [mul_left_comm M.card 2]
  rw [mul_comm A.card M.card] at lower
  omega

end Local161

/-! ## Disjoint omitted triples -/

open Finset Transfer161
open scoped Classical

namespace Local161

/-- The uncovered vertices of a maximum matching of missing triples
form a clique in the prescribed family. -/
lemma matching_set {k t : ℕ} {S : Edge t} {F : Pattern t}
    (h : ∀ T : Edge t, T.card = k → ¬ T.powersetCard 3 ⊆ F) :
    ∃ M : Pattern t, M ⊆ (S.powersetCard 3 \ F) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ S.card < k + 3*M.card := by
  let H : Pattern t := S.powersetCard 3 \ F
  let A := H.powerset.filter fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f
  have ne : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨M, hm, hmax⟩ := A.exists_max_image Finset.card ne
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hm
  have hM : M ⊆ H := mem_powerset.mp hsub
  refine ⟨M, hM, hdis, ?_⟩
  let V := M.biUnion id
  have bound : V.card ≤ 3*M.card := by
    calc
      V.card ≤ ∑ e ∈ M, e.card := card_biUnion_le
      _ ≤ ∑ _e ∈ M, 3 := by
        exact sum_le_sum fun e he => (mem_powersetCard.mp (mem_sdiff.mp (hM he)).1).2.le
      _ = 3*M.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hVS : V ⊆ S := by
    intro v hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    exact (mem_powersetCard.mp (mem_sdiff.mp (hM he)).1).1 hve
  by_contra! hlarge
  have enough : k ≤ (S \ V).card := by
    rw [card_sdiff_of_subset hVS]
    omega
  obtain ⟨T, hs, hcard⟩ := exists_subset_card_eq enough
  apply h T hcard
  intro e he
  obtain ⟨hes, he3⟩ := mem_powersetCard.mp he
  by_contra hef
  have heH : e ∈ H := mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨fun _ hv => (mem_sdiff.mp (hs (hes hv))).1, he3⟩, hef⟩
  have fresh (f) (hf : f ∈ M) : Disjoint e f := by
    refine disjoint_left.mpr fun v hv hvf => ?_
    exact (mem_sdiff.mp (hs (hes hv))).2 (mem_biUnion.mpr ⟨f,hf,hvf⟩)
  have hem : e ∉ M := by
    intro hem
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by omega)
    exact disjoint_left.mp (fresh e hem) hv hv
  have bigger : insert e M ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heH hM), ?_⟩
    intro f hf' g hg' hne
    rcases mem_insert.mp hf' with rfl | hf <;> rcases mem_insert.mp hg' with rfl | hg
    · exact (hne rfl).elim
    · exact fresh _ hg
    · exact (fresh _ hf).symm
    · exact hdis _ hf _ hg hne
  have hmle := hmax _ bigger
  rw [card_insert_of_notMem hem] at hmle
  omega

end Local161

/-! ## Optimization with all positions active -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical

namespace Local161
variable {n t k B : ℕ} {W : Family n t} {c : Col n} {b : Bool} {F : Pattern t}

def Peak (W : Family n t) (c : Col n) (b : Bool) (B : ℕ) (F : Pattern t) : Prop :=
  F ⊆ univ.powersetCard 3 ∧ ∀ H : Pattern t, H ⊆ univ.powersetCard 3 →
    B^H.card * (keep W c b H).card ≤ B^F.card * (keep W c b F).card

lemma exists_peak (W : Family n t) (c : Col n) (b : Bool) (B : ℕ) :
    ∃ F, Peak W c b B F := by
  obtain ⟨F,hf,hm⟩ := (univ.powersetCard 3 : Pattern t).powerset.exists_max_image
    (fun H => B^H.card * (keep W c b H).card) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  exact ⟨F, mem_powerset.mp hf, fun H hh => hm H (mem_powerset.mpr hh)⟩

lemma Peak.start (p : Peak W c b B F) :
    W.card ≤ B^F.card * (keep W c b F).card := by
  simpa [keep] using p.2 ∅ (empty_subset _)

lemma Peak.add (p : Peak W c b B F) (hp : 0 < B)
    {H : Pattern t} (hH : H ⊆ univ.powersetCard 3 \ F) :
    B^H.card * (keep W c b (H ∪ F)).card ≤ (keep W c b F).card := by
  have hsub : H ⊆ univ.powersetCard 3 := hH.trans sdiff_subset
  have dis : Disjoint H F := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hH h)).2 h'
  have h := p.2 (H ∪ F) (union_subset hsub p.1)
  rw [card_union_of_disjoint dis, pow_add, mul_comm (B^H.card),mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

lemma Peak.drop (p : Peak W c b B F) (hp : 0 < B)
    {H : Pattern t} {d : ℕ} (hH : H ⊆ F) (hd : F.card ≤ H.card + d) :
    (keep W c b H).card ≤ B^d * (keep W c b F).card := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B^H.card by positivity)
  rw [← mul_assoc, ← pow_add]
  exact (p.2 H (hH.trans p.1)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp hd))

lemma Peak.one (p : Peak W c b B F) (hp : 0 < B) {e : Edge t}
    (he : e ∈ univ.powersetCard 3 \ F) :
    B * (keep W c b (insert e F)).card ≤ (keep W c b F).card := by
  simpa using p.add hp (singleton_subset_iff.mpr he)

/-- A constrained clique on k positions yields a clique in the original coloring. -/
lemma Peak.no_full (p : Peak W c b B F) (hw : W.Nonempty) (hk : 3 ≤ k)
    (h : ¬ ∃ T : Finset (Fin n), T.card = k ∧ Mono 3 c b T) :
    ∀ S : Edge t, S.card = k → ¬ S.powersetCard 3 ⊆ F := by
  intro S hs hsF
  have ha := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (card_pos.mpr hw) p.start)
  obtain ⟨x,hx⟩ := card_pos.mp ha
  have ok : ∀ e ∈ S.powersetCard 3, OK c b x e := fun e he => (mem_filter.mp hx).2 e (hsF he)
  apply h
  apply full_clique (g := c) hk hs.ge
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,ok,ok⟩⟩

end Local161

/-! ## Simultaneous obstructions on any starting family -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical
namespace Local161
variable {n t k B : ℕ} {W : Family n t} {c : Col n} {b : Bool} {F : Pattern t}

/-- At a maximum, each omitted triple gives a large, biased test
    for at least three quarters of the surviving tuples. -/
theorem Peak.locally (p : Peak W c b B F) (hb : 16 ≤ B)
    {e : Edge t} (he : e ∈ univ.powersetCard 3 \ F) :
    4 * ((keep W c b F).filter fun x => ¬ Strong W c b F B (B^(t^2)) x e).card ≤
      (keep W c b F).card := by
  have hp : 0 < B := by omega
  have hm := (mem_sdiff.mp he).1
  refine strong_bound hb (by positivity) (p.one hp he)
    (p.drop hp (filter_subset _ _) (single_drop p.1 (mem_powersetCard.mp hm).2))
    ?_
  rw [← pow_mul, Nat.mul_comm (t^2)]
  exact p.drop hp inter_subset_left (drop_bound p.1 hm)

/-- For any starting family W, excluding one color forces many disjoint
    local failures of that color around the same tuples. -/
theorem simultaneous (hw : W.Nonempty) (hb : 16 ≤ B) (hk : 3 ≤ k) (_ht : k ≤ t)
    (h : ¬ ∃ T : Finset (Fin n), T.card = k ∧ Mono 3 c b T) :
    ∃ F M : Pattern t, Peak W c b B F ∧
      W.card ≤ B^F.card * (keep W c b F).card ∧
      M ⊆ (univ.powersetCard 3 \ F) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ t < k + 3*M.card ∧
      (keep W c b F).card ≤ 2 * ((keep W c b F).filter fun x =>
        M.card ≤ 2 * (M.filter fun e => Strong W c b F B (B^(t^2)) x e).card).card := by
  obtain ⟨F,p⟩ := exists_peak W c b B
  obtain ⟨M,hs,hd,hm⟩ := matching_set (S := univ) (p.no_full hw hk h)
  rw [card_univ,Fintype.card_fin] at hm
  exact ⟨F,M,p,p.start,hs,hd,hm,frequent _ _ (Strong W c b F B (B^(t^2))) fun _ he => p.locally hb (hs he)⟩

end Local161
#print axioms Local161.Peak.add
#print axioms Local161.Peak.drop
#print axioms Local161.Peak.locally
#print axioms Local161.simultaneous

/-! ## A penalty for each omission on a variable set of positions -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical
namespace Local161
variable {n t r B R : ℕ} {W : Family n t} {c : Col n} {b : Bool}
  {F : Pattern t} {S : Edge t}

def holes (S : Edge t) (F : Pattern t) : ℕ := (S.powersetCard 3 \ F).card

def Best (W : Family n t) (c : Col n) (b : Bool) (B R : ℕ) (S : Edge t) (F : Pattern t) : Prop :=
  F ⊆ S.powersetCard 3 ∧ ∀ T : Edge t, ∀ H : Pattern t, H ⊆ T.powersetCard 3 →
    R^T.card * (keep W c b H).card * B^holes S F ≤
      R^S.card * (keep W c b F).card * B^holes T H

lemma exists_best (W : Family n t) (c : Col n) (b : Bool) (R : ℕ) (hb : 0 < B) :
    ∃ S F, Best W c b B R S F := by
  let A := univ.filter fun p : Edge t × Pattern t => p.2 ⊆ p.1.powersetCard 3
  have hA : A.Nonempty := ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,empty_subset _⟩⟩
  let score (p : Edge t × Pattern t) : ℚ :=
    (↑(R^p.1.card * (keep W c b p.2).card : ℕ) : ℚ) / ↑(B^holes p.1 p.2 : ℕ)
  obtain ⟨⟨S,F⟩,hf,hm⟩ := A.exists_max_image score hA
  refine ⟨S,F,(mem_filter.mp hf).2,fun T H h => ?_⟩
  have hq := hm (T,H) (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold score at hq
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hq
  exact_mod_cast hq

lemma Best.large (p : Best W c b B R S F) (hb : 0 < B) (hr : 0 < R)
    {F₀ : Pattern t} (hf : F₀ ⊆ univ.powersetCard 3)
    (h : R^r * W.card * B^holes univ F₀ < R^t * (keep W c b F₀).card) :
    r < S.card ∧ W.card < R^S.card * (keep W c b F).card := by
  have hh := p.2 univ F₀ hf
  rw [card_univ,Fintype.card_fin] at hh
  have hj : R^r * W.card < R^S.card * (keep W c b F).card := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (B^holes univ F₀))
    exact h.trans_le ((Nat.le_mul_of_pos_right _ (by positivity : 0 < B^holes S F)).trans hh)
  refine ⟨?_,(Nat.le_mul_of_pos_left _ (by positivity : 0 < R^r)).trans_lt hj⟩
  by_contra! hsmall
  exact hj.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right hr hsmall) (card_filter_le _ _))

lemma Best.fixed (p : Best W c b B R S F) (hb : 0 < B) (hr : 0 < R)
    {H : Pattern t} (hH : H ⊆ S.powersetCard 3) :
    B^H.card * (keep W c b H).card ≤ B^F.card * (keep W c b F).card := by
  have h := p.2 S H hH
  rw [mul_assoc, mul_assoc (R^S.card)] at h
  have h' := Nat.le_of_mul_le_mul_left h (by positivity)
  have eq : holes S F + F.card = holes S H + H.card := by
    unfold holes
    rw [card_sdiff_of_subset p.1,card_sdiff_of_subset hH,
      Nat.sub_add_cancel (card_le_card p.1), Nat.sub_add_cancel (card_le_card hH)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B^(holes S F + F.card) by positivity)
  calc
    _ = (B^F.card * B^H.card) * ((keep W c b H).card * B^holes S F) := by rw [pow_add]; ac_rfl
    _ ≤ (B^F.card * B^H.card) * ((keep W c b F).card * B^holes S H) := Nat.mul_le_mul_left _ h'
    _ = _ := by rw [eq,pow_add]; ac_rfl

end Local161

/-! ## Changing the set of positions -/

open Finset Transfer161

namespace Local161

lemma remote_sub {t : ℕ} {S e : Edge t} {F : Pattern t} (h : F ⊆ S.powersetCard 3) :
    remote F e ⊆ (S \ e).powersetCard 3 := by
  intro u hu
  obtain ⟨hf, he⟩ := mem_inter.mp hu
  obtain ⟨hs, h3⟩ := mem_powersetCard.mp (h hf)
  have hd := (mem_powersetCard.mp he).1
  refine mem_powersetCard.mpr ⟨?_, h3⟩
  intro v hv
  exact mem_sdiff.mpr ⟨hs hv, (mem_sdiff.mp (hd hv)).2⟩

/-- Deleting the positions of a triple cannot create new missing tests. -/
lemma prune_cost {t B R : ℕ} {S e : Edge t} {F : Pattern t}
    (hb : 0 < B) (hr : 0 < R) (h : e ∈ S.powersetCard 3) :
    R^S.card * B^(((S \ e).powersetCard 3 \ remote F e).card) ≤
      R^3 * R^(S \ e).card * B^(S.powersetCard 3 \ F).card := by
  obtain ⟨hs, h3⟩ := mem_powersetCard.mp h
  have le : S.card ≤ 3 + (S \ e).card := by
    rw [card_sdiff_of_subset hs, h3]
    omega
  rw [← pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right hr le)
    (Nat.pow_le_pow_right hb (card_le_card ?_))
  intro u hu
  obtain ⟨hu, hmiss⟩ := mem_sdiff.mp hu
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hu
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans sdiff_subset, hcard⟩, ?_⟩
  intro hf
  apply hmiss
  refine mem_inter.mpr ⟨hf, mem_powersetCard.mpr ⟨?_, hcard⟩⟩
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hsub hv)).2⟩

end Local161

/-! ## Sharpening the local estimates from a partial pattern -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical
namespace Local161
variable {n t k r B R : ℕ} {W : Family n t} {c : Col n} {b : Bool}
  {F : Pattern t} {S e : Edge t}

lemma Best.prune (p : Best W c b B R S F) (hb : 0 < B) (hr : 0 < R)
    (he : e ∈ S.powersetCard 3) :
    (keep W c b (remote F e)).card ≤ R^3 * (keep W c b F).card := by
  let U := S \ e
  let H := remote F e
  have h := p.2 U H (remote_sub p.1)
  have hj : R^S.card * B^holes U H ≤ R^3 * R^U.card * B^holes S F :=
    prune_cost hb hr he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R^U.card * B^holes S F by positivity)
  calc
    _ = R^U.card * (keep W c b H).card * B^holes S F := by unfold H; ac_rfl
    _ ≤ _ := h
    _ = R^S.card * B^holes U H * (keep W c b F).card := by ac_rfl
    _ ≤ R^3 * R^U.card * B^holes S F * (keep W c b F).card := Nat.mul_le_mul_right _ hj
    _ = _ := by ac_rfl

theorem Best.locally (p : Best W c b B R S F) (hb : 16 ≤ B) (hr : 0 < R)
    (he : e ∈ S.powersetCard 3 \ F) :
    4 * ((keep W c b F).filter fun x => ¬ Strong W c b F B R x e).card ≤
      (keep W c b F).card := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp he
  have hp : 0 < B := by omega
  refine strong_bound hb hr ?_ ?_ (p.prune hp hr hm)
  · have h := p.fixed hp hr (insert_subset hm p.1)
    rw [card_insert_of_notMem hn,pow_succ,mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  · have hsub : singles F e ⊆ F := filter_subset _ _
    have h := p.fixed hp hr (hsub.trans p.1)
    have hf : F ⊆ univ.powersetCard 3 := by
      intro u hu
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (p.1 hu)).2⟩
    have d := single_drop hf (mem_powersetCard.mp hm).2
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B^(singles F e).card by positivity)
    rw [← mul_assoc, ← pow_add]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp d))

/-- A large starting count with few missing constraints permits a higher
    penalty per omission at a fixed cost for freeing three positions. -/
theorem sharpen (hb : 16 ≤ B) (hr : 0 < R) (hk : 3 ≤ k)
    {F₀ : Pattern t} (hf : F₀ ⊆ univ.powersetCard 3)
    (h₀ : R^r * W.card * B^holes univ F₀ < R^t * (keep W c b F₀).card)
    (h : ¬ ∃ T : Finset (Fin n), T.card = k ∧ Mono 3 c b T) :
    ∃ S : Edge t, ∃ F M : Pattern t, Best W c b B R S F ∧ r < S.card ∧
      W.card < R^S.card * (keep W c b F).card ∧
      M ⊆ (S.powersetCard 3 \ F) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ S.card < k + 3*M.card ∧
      (keep W c b F).card ≤ 2 * ((keep W c b F).filter fun x =>
        M.card ≤ 2 * (M.filter fun e => Strong W c b F B R x e).card).card := by
  have hp : 0 < B := by omega
  obtain ⟨S,F,p⟩ := exists_best W c b R hp
  obtain ⟨hs,hz⟩ := p.large hp hr hf h₀
  have no : ∀ T : Edge t, T.card = k → ¬ T.powersetCard 3 ⊆ F := by
    intro T ht htF
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hz))
    have ok : ∀ e ∈ T.powersetCard 3, OK c b x e := fun e he => (mem_filter.mp hx).2 e (htF he)
    apply h
    apply full_clique (g := c) hk ht.ge
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,ok,ok⟩⟩
  obtain ⟨M,hM,hd,hm⟩ := matching_set (S := S) no
  exact ⟨S,F,M,p,hs,hz,hM,hd,hm,frequent _ _ (Strong W c b F B R)
    fun _ he => p.locally hb hr (hM he)⟩

end Local161
#print axioms Local161.Best.locally
#print axioms Local161.sharpen
