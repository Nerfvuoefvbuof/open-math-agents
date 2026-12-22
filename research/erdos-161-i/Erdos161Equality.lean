/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Induced restrictions at the rounded boundary
@Nerfvuoefvbuof with Codex

See Equality.md. These are necessary conditions, not a proof of strictness.
-/
import Erdos161Fourteen

open Finset Transfer161 Local161 Rows161 Match161 Twin161
open scoped Classical

namespace Equality161

variable {n t A s w : ℕ} {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}

/-- Use the second optimizer as a competitor at the first price, then
    restrict the first optimizer and use it at the second price. -/
lemma transfer (htn : t ≤ n)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') (U : Edge t) :
    A*U.card + s*holes S F + s*holes S' F' ≤ A*S.card + 2*s*holes U F := by
  let W := tuples n t
  let X := keep W c b F
  let G := F ∩ U.powersetCard 3
  have hw : 0 < W.card := by
    unfold W
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  have hx : 0 < X.card := mass_pos hw (by positivity) p
  have sub : X.card ≤ (keep W c b G).card := by
    apply card_le_card
    intro x hx'
    obtain ⟨hw',hf⟩ := mem_filter.mp hx'
    exact mem_filter.mpr ⟨hw', fun e he => hf e (mem_inter.mp he).1⟩
  have he : holes U G = holes U F := by
    unfold holes G
    congr 1
    ext e
    simp only [mem_sdiff,mem_inter]
    tauto
  have h₁ := p.2 S' F' q.1
  have h₂ := q.2 U G inter_subset_right
  rw [he] at h₂
  simp only [← pow_mul] at h₁ h₂
  have h₃ : 2^(A*U.card) * X.card * 2^(2*s*holes S' F') ≤
      2^(A*S'.card) * (keep W c b F').card * 2^(2*s*holes U F) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sub)).trans h₂
  have hpow : (2:ℕ)^(A*U.card+2*s*holes S' F'+s*holes S F) ≤
      2^(A*S.card+s*holes S' F'+2*s*holes U F) := by
    apply Nat.le_of_mul_le_mul_right _ hx
    simp only [pow_add]
    calc
      _ = (2^(A*U.card)*X.card*2^(2*s*holes S' F'))*2^(s*holes S F) := by ring
      _ ≤ _ := Nat.mul_le_mul_right (2^(s*holes S F)) h₃
      _ = (2^(A*S'.card)*(keep W c b F').card*2^(s*holes S F))*2^(2*s*holes U F) := by ring
      _ ≤ _ := Nat.mul_le_mul_right (2^(2*s*holes U F)) h₁
      _ = _ := by unfold X W; ring
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  linarith only [h]

def Bound (F : Pattern t) : Prop :=
  ∀ U : Edge t, 195 * U.card ≤ 104*t + 5*holes U F

/-- The bound can be used directly with counts of omitted triples. -/
theorem induced (htn : t ≤ n) (ha : A = 78*s+w) (hw : 2*(w*t)+2 < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F')
    (h : holes S F = 26*t) (h' : 5*holes S' F' = 52*t) : Bound F := by
  intro U
  have ht : S.card ≤ t := by simpa using card_le_univ S
  have hm := (transfer htn p q U).trans (Nat.add_le_add_right (Nat.mul_le_mul_left A ht) _)
  rw [ha,h] at hm
  have hd : 5 ∣ t := by omega
  by_contra! he
  have hgap : 104*t + 5*holes U F + 5 ≤ 195*U.card := by omega
  linarith only [hm,hw,Nat.mul_le_mul_left s hgap,congrArg (s * ·) h',Nat.zero_le (w*U.card)]

theorem at_equality (ht : 0 < t) (hn : 2*t^2 ≤ n) (ha : A = 78*s+w)
    (hw : 2*(w*t)+2 < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F')
    (eq : 234*(s:ℝ)*t ≤ 5*Separate161.pair n t A s c b S S' F F') :
    Bound F := by
  obtain ⟨h,h',_⟩ := Fourteen161.rigid ht hn ha hw p q eq
  exact induced (by nlinarith) ha hw p q h h'

theorem no_holes (hb : Bound F) (U : Edge t) (hu : holes U F = 0) :
    15*U.card ≤ 8*t := by have := hb U; omega

/-- At any tight set, removing a vertex cannot improve the score. -/
lemma tight_cap (hb : Bound F) (U : Edge t)
    (hu : 195*U.card = 104*t + 5*holes U F) (i : Fin t) (hi : i ∈ U) :
    deg U F i ≤ 39 := by
  have hp := hb (U.erase i)
  rw [card_erase_of_mem hi] at hp
  have hs : holes (U.erase i) F + deg U F i ≤ holes U F := by
    unfold holes deg
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨het,hout⟩ := mem_sdiff.mp he
        obtain ⟨hsub,h3⟩ := mem_powersetCard.mp het
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans (erase_subset _ _),h3⟩,hout⟩
      · exact (mem_filter.mp he).1
    · refine disjoint_left.mpr fun e he hd => ?_
      have hsub := (mem_powersetCard.mp (mem_sdiff.mp he).1).1
      exact (mem_erase.mp (hsub (mem_filter.mp hd).2)).1 rfl
  omega

/-- A tight set has at most four fifths of the positions. At that size
    every remaining vertex has exactly 39 induced omissions. -/
theorem tight_size (hb : Bound F) (U : Edge t)
    (hu : 195*U.card = 104*t + 5*holes U F) :
    5*U.card ≤ 4*t ∧ (5*U.card = 4*t → ∀ i ∈ U, deg U F i = 39) := by
  have hd := tight_cap hb U hu
  have sum := sum_degrees U F
  have hs : ∑ i ∈ U, deg U F i ≤ ∑ _i ∈ U, 39 := sum_le_sum hd
  rw [sum_const,smul_eq_mul] at hs
  refine ⟨by omega,?_⟩
  intro he i hi
  by_contra! hh
  have hlt : ∑ i ∈ U, deg U F i < ∑ _i ∈ U, 39 :=
    sum_lt_sum hd ⟨i,hi,lt_of_le_of_ne (hd i hi) hh⟩
  rw [sum_const,smul_eq_mul] at hlt
  omega

/-- Removing a set meeting each omission in at most one point. -/
lemma count_removed (F : Pattern t) (X : Edge t)
    (hd : ∀ i ∈ X, deg univ F i = 78)
    (hx : ∀ e ∈ (univ : Edge t).powersetCard 3 \ F, (X ∩ e).card ≤ 1) :
    holes (univ \ X) F + 78 * X.card ≤ holes univ F := by
  let M := (univ : Edge t).powersetCard 3 \ F
  have sum : 78*X.card = ∑ e ∈ M, (X ∩ e).card := by
    calc
      _ = ∑ _i ∈ X, 78 := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
      _ = ∑ i ∈ X, deg univ F i := sum_congr rfl fun i hi => (hd i hi).symm
      _ = ∑ e ∈ M, (X.filter fun i => i ∈ e).card := by
        unfold M deg
        simp_rw [card_filter]
        rw [sum_comm]
      _ = _ := by simp [filter_mem_eq_inter]
  have rest : holes (univ \ X) F ≤ ∑ e ∈ M, (1 - (X ∩ e).card) := by
    let R := (univ \ X).powersetCard 3 \ F
    have sub : R ⊆ M := by
      intro e he
      obtain ⟨hes,hout⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hes).2⟩,hout⟩
    calc
      _ = ∑ e ∈ R, (1 - (X ∩ e).card) := by
        have hp : ∀ e ∈ R, (1 - (X ∩ e).card) = 1 := by
          intro e he
          have hsub := (mem_powersetCard.mp (mem_sdiff.mp he).1).1
          have hdis : Disjoint X e := disjoint_left.mpr fun j hj hje =>
            (mem_sdiff.mp (hsub hje)).2 hj
          rw [disjoint_iff_inter_eq_empty.mp hdis,card_empty,Nat.sub_zero]
        rw [sum_congr rfl hp,sum_const,smul_eq_mul,Nat.mul_one]
        rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  rw [sum]
  apply le_trans (Nat.add_le_add_right rest _)
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _e ∈ M, 1 := sum_le_sum fun e he => by have := hx e he; omega
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_one]; rfl

theorem independent (hb : Bound F) (h : holes univ F = 26*t) (X : Edge t)
    (hd : ∀ i ∈ X, deg univ F i = 78)
    (hx : ∀ e ∈ (univ : Edge t).powersetCard 3 \ F, (X ∩ e).card ≤ 1) :
    5*X.card ≤ t ∧ (5*X.card = t → ∀ i ∈ univ \ X, deg (univ \ X) F i = 39) := by
  have hc := count_removed F X hd hx
  have hu := hb (univ \ X)
  have hs : (univ \ X).card + X.card = t := by
    rw [card_sdiff_add_card_eq_card (subset_univ X),card_univ,Fintype.card_fin]
  refine ⟨by omega,?_⟩
  intro he
  exact (tight_size hb (univ \ X) (by omega)).2 (by omega)

end Equality161

#print axioms Equality161.tight_cap
#print axioms Equality161.tight_size
#print axioms Equality161.count_removed
#print axioms Equality161.independent

#print axioms Equality161.transfer
#print axioms Equality161.induced
#print axioms Equality161.at_equality
#print axioms Equality161.no_holes
