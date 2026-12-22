/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Fixed two-scale improvements with a choice of budgets
@Nerfvuoefvbuof with Codex

Partial result. See Choice.md for the quantifiers and limitations.
-/
import Erdos161Twins

open Finset Transfer161 Local161 Rows161 Match161
open scoped Classical

namespace Twin161

/-- Compare two prices with potentially different rewards for active positions. -/
lemma cross {n t A B s v : ℕ} (ht : 0 < t) (hn : 2*t^2 ≤ n)
    {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (p' : Best (tuples n t) c b (2^v) (2^B) S' F') :
    s*holes S F + 3*(v*holes S' F') + A*S'.card ≤ A*t + 1 + s*holes S' F' + B*S'.card := by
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
  have lower : 2^(3*(v*holes S' F')) * Z ≤ 2^(B*S'.card) * X.card :=
    project_bound S' F' X hx (loom _ hx) (Match161.drop p')
  have upper : 2^(A*S.card) * (keep W c b F).card ≤ 2^(A*t+1) * Z := by
    have sz : S.card ≤ t := by simpa using card_le_univ S
    rw [pow_add, pow_one, mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A sz))
      ((card_filter_le ..).trans (workspace ht hn))
  have compare := p.2 S' F' p'.1
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at compare
  have powers : (2:ℕ)^(s*holes S F + 3*(v*holes S' F') + A*S'.card) ≤
      2^(A*t + 1 + s*holes S' F' + B*S'.card) := by
    apply Nat.le_of_mul_le_mul_right _ hZ
    calc
      _ = (2^(3*(v*holes S' F')) * Z) * (2^(A*S'.card) * 2^(s*holes S F)) := by
        rw [pow_add, pow_add]
        ac_rfl
      _ ≤ (2^(B*S'.card) * X.card) * (2^(A*S'.card) * 2^(s*holes S F)) :=
        Nat.mul_le_mul_right _ lower
      _ = (2^(A*S'.card) * X.card * 2^(s*holes S F)) * 2^(B*S'.card) := by ac_rfl
      _ ≤ (2^(A*t+1)*Z*2^(s*holes S' F')) * 2^(B*S'.card) :=
        Nat.mul_le_mul_right _ (compare.trans (Nat.mul_le_mul_right _ upper))
      _ = _ := by
        rw [pow_add (2:ℕ) (A*t+1+s*holes S' F') (B*S'.card),
          pow_add (2:ℕ) (A*t+1) (s*holes S' F')]
        ac_rfl
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers

end Twin161

open Finset Transfer161 Local161 Rows161 Match161 Twin161
open scoped Classical

namespace Choice161

variable {n t u m s v A : ℕ} {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}

lemma separate (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (hs : v ≤ s ∨ 2*s ≤ v)
    (p : Best (tuples n t) c b (2^s) (2^(3*m)) S F)
    (p' : Best (tuples n t) c b (2^v) (2^(4*m)) S' F') :
    13*(s*holes S F) ≤ 4*(3*m*t+1) ∨ 13*(v*holes S' F') ≤ 4*(4*m*t+1) := by
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    apply Fintype.card_pos_iff.mpr
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin]
    nlinarith
  rcases hs with he | he
  · have hc := cross ht hn p' p
    have hd := cap hw p
    have hv := Nat.mul_le_mul_right (holes S F) he
    simp only [Nat.mul_assoc] at hc hd ⊢
    omega
  · have hc := cross ht hn p p'
    have hv := Nat.mul_le_mul_right (holes S' F') he
    have sz : S'.card ≤ t := by simpa using card_le_univ S'
    have hz := Nat.mul_le_mul_left m sz
    simp only [Nat.mul_assoc] at hc hv ⊢
    omega

def Small (n t u A : ℕ) (c : Col n) (b : Bool) : Prop :=
  ∀ (i : ℕ) (S : Edge t) (F : Pattern t),
    Best (tuples n t) c b (2^(u*2^i)) (2^A) S F →
    13*((u*2^i)*holes S F) ≤ 4*(A*t+1)

theorem select_budget (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (u m : ℕ) (c : Col n) (b : Bool) :
    Small n t u (3*m) c b ∨ Small n t u (4*m) c b := by
  by_contra! h
  unfold Small at h
  push Not at h
  obtain ⟨⟨i,S,F,p,hp⟩,⟨j,S',F',p',hp'⟩⟩ := h
  have hs : u*2^j ≤ u*2^i ∨ 2*(u*2^i) ≤ u*2^j := by
    rcases le_or_gt j i with he | he
    · exact .inl (Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) he))
    · right
      rw [show 2*(u*2^i) = u*2^(i+1) by rw [pow_succ]; ring]
      exact Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) he)
  exact (separate ht hn hs p p').elim (not_le.mpr hp) (not_le.mpr hp')

def Pairs (n t u A : ℕ) (c : Col n) (b : Bool) : Prop :=
  ∀ (i : ℕ) (S S' : Edge t) (F F' : Pattern t),
    let s := u*2^i
    Best (tuples n t) c b (2^s) (2^A) S F →
    Best (tuples n t) c b (2^(2*s)) (2^A) S' F' →
    65*((s:ℝ)*imbalance (tuples n t) c b (2^s) (2^A) S F +
      2*s*imbalance (tuples n t) c b (2^(2*s)) (2^A) S' F') ≤ 38*(A*t+1:ℝ)

lemma pairs_of_small (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (h : Small n t u A c b) : Pairs n t u A c b := by
  intro i S S' F F' s p p'
  have hx : 13*(s*holes S F) ≤ 4*(A*t+1) := h i S F p
  have hc := pay_two ht hn p p'
  have hz : 65*(s*holes S F + 2*s*holes S' F') ≤ 38*(A*t+1) := by
    rw [Nat.mul_assoc 5] at hc
    rw [Nat.mul_assoc 2]
    omega
  calc
    _ ≤ 65*((s:ℝ)*(holes S F:ℝ) + 2*s*(holes S' F':ℝ)) := by
      have h₁ := imbalance_le (tuples n t) c b (2^s) (2^A) S F
      have h₂ := imbalance_le (tuples n t) c b (2^(2*s)) (2^A) S' F'
      gcongr
    _ ≤ _ := by exact_mod_cast hz

/-- In each coloring and for a given color, one of two budgets works for all
    consecutive pairs of scales, including all choices among tied optima. -/
theorem two_budgets (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (u m : ℕ) (c : Col n) (b : Bool) :
    Pairs n t u (3*m) c b ∨ Pairs n t u (4*m) c b :=
  (select_budget ht hn u m c b).imp (pairs_of_small ht hn) (pairs_of_small ht hn)


def SmallBoth (n t u A : ℕ) (c : Col n) (b : Bool) : Prop :=
  ∀ (i : ℕ) (S : Edge t) (F : Pattern t),
    Best (tuples n t) c b (2^(u*2^i)) (2^A) S F →
    19*((u*2^i)*holes S F) ≤ 6*(A*t+1)

lemma separate_both {B : ℕ} (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (hAB : 6*A ≤ 5*B) (hBA : 2*B ≤ 3*A) (u : ℕ) (c : Col n) (b : Bool) :
    SmallBoth n t u A c b ∨ SmallBoth n t u B c b := by
  by_contra! h
  unfold SmallBoth at h
  push Not at h
  obtain ⟨⟨i,S,F,p,hp⟩,⟨j,S',F',p',hp'⟩⟩ := h
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    apply Fintype.card_pos_iff.mpr
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin]
    nlinarith
  rcases le_or_gt j i with he | he
  · have hv := Nat.mul_le_mul_right (holes S F)
      (Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide : 0 < 2) he))
    have hc := cross ht hn p' p
    have hd := cap hw p
    have hAt : 0 < A := by
      by_contra! hA
      have : A = 0 := by omega
      subst A
      rw [Nat.mul_assoc 3] at hd
      simp only [Nat.zero_mul] at hd hp
      omega
    have hvv : 19*(A*S.card) ≥ 18*(A*t) := by
      rw [Nat.mul_assoc 3] at hd
      omega
    have hS : 18*t ≤ 19*S.card := by
      apply Nat.le_of_mul_le_mul_left _ hAt
      rw [Nat.mul_left_comm A 18, Nat.mul_left_comm A 19]
      exact hvv
    have h3 := Nat.mul_le_mul_right t hAB
    have h4 : 95*((B-A)*S.card) ≥ 90*((B-A)*t) := by
      have := Nat.mul_le_mul_left (B-A) hS
      rw [Nat.mul_left_comm (B-A) 18, Nat.mul_left_comm (B-A) 19] at this
      omega
    rw [Nat.sub_mul, Nat.sub_mul] at h4
    have hb := Nat.mul_le_mul_right S.card (show A ≤ B by omega)
    have hb' := Nat.mul_le_mul_right t (show A ≤ B by omega)
    rw [Nat.mul_assoc 6, Nat.mul_assoc 5] at h3
    omega
  · have hle : 2*(u*2^i) ≤ u*2^j := by
      rw [show 2*(u*2^i) = u*2^(i+1) by rw [pow_succ]; ring]
      exact Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) he)
    have hv := Nat.mul_le_mul_right (holes S' F') hle
    have hc := cross ht hn p p'
    have hsize : S'.card ≤ t := by simpa using card_le_univ S'
    have hb := Nat.mul_le_mul_right t hBA
    have hz := Nat.mul_le_mul_left (B-A) hsize
    rw [Nat.sub_mul, Nat.sub_mul] at hz
    have hb' := Nat.mul_le_mul_right S'.card (show A ≤ B by omega)
    have hb'' := Nat.mul_le_mul_right t (show A ≤ B by omega)
    rw [Nat.mul_assoc 2, Nat.mul_assoc 3] at hb
    rw [Nat.mul_assoc 2] at hv
    omega

def Joint (n t u A : ℕ) (c : Col n) (b : Bool) : Prop :=
  ∀ (i : ℕ) (S S' : Edge t) (F F' : Pattern t),
    let s := u*2^i
    Best (tuples n t) c b (2^s) (2^A) S F →
    Best (tuples n t) c b (2^(2*s)) (2^A) S' F' →
    95*((s:ℝ)*imbalance (tuples n t) c b (2^s) (2^A) S F +
      2*s*imbalance (tuples n t) c b (2^(2*s)) (2^A) S' F') ≤ 56*(A*t+1:ℝ)

lemma joint_of_small (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (h : SmallBoth n t u A c b) : Joint n t u A c b := by
  intro i S S' F F' s p p'
  have hx : 19*(s*holes S F) ≤ 6*(A*t+1) := h i S F p
  have hc := pay_two ht hn p p'
  have hz : 95*(s*holes S F + 2*s*holes S' F') ≤ 56*(A*t+1) := by
    rw [Nat.mul_assoc 5] at hc
    rw [Nat.mul_assoc 2]
    omega
  calc
    _ ≤ 95*((s:ℝ)*(holes S F:ℝ) + 2*s*(holes S' F':ℝ)) := by
      have h₁ := imbalance_le (tuples n t) c b (2^s) (2^A) S F
      have h₂ := imbalance_le (tuples n t) c b (2^(2*s)) (2^A) S' F'
      gcongr
    _ ≤ _ := by exact_mod_cast hz


private lemma pick_three {J K L : Bool → Prop}
    (h₁ : ∀ b, J b ∨ K b) (h₂ : ∀ b, K b ∨ L b) (h₃ : ∀ b, J b ∨ L b) :
    (∀ b, J b) ∨ (∀ b, K b) ∨ (∀ b, L b) := by
  simp only [Bool.forall_bool]
  have hf := h₁ false
  have ht' := h₁ true
  have hf₂ := h₂ false
  have ht₂ := h₂ true
  have hf₃ := h₃ false
  have ht₃ := h₃ true
  tauto

/-- One budget among three suffices for both colors and every dyadic pair. -/
theorem three_budgets (ht : 0 < t) (hn : 2*t^2 ≤ n) (u m : ℕ) (c : Col n) :
    (∀ b : Bool, Joint n t u (25*m) c b) ∨ (∀ b : Bool, Joint n t u (30*m) c b) ∨
      (∀ b : Bool, Joint n t u (36*m) c b) := by
  have h₁ (b : Bool) : Joint n t u (25*m) c b ∨ Joint n t u (30*m) c b :=
    (separate_both (A:=25*m) (B:=30*m) ht hn (by omega) (by omega) u c b).imp
      (joint_of_small ht hn) (joint_of_small ht hn)
  have h₂ (b : Bool) : Joint n t u (30*m) c b ∨ Joint n t u (36*m) c b :=
    (separate_both (A:=30*m) (B:=36*m) ht hn (by omega) (by omega) u c b).imp
      (joint_of_small ht hn) (joint_of_small ht hn)
  have h₃ (b : Bool) : Joint n t u (25*m) c b ∨ Joint n t u (36*m) c b :=
    (separate_both (A:=25*m) (B:=36*m) ht hn (by omega) (by omega) u c b).imp
      (joint_of_small ht hn) (joint_of_small ht hn)
  exact pick_three h₁ h₂ h₃

end Choice161

#print axioms Twin161.cross
#print axioms Choice161.separate
#print axioms Choice161.select_budget
#print axioms Choice161.two_budgets
#print axioms Choice161.separate_both
#print axioms Choice161.three_budgets
