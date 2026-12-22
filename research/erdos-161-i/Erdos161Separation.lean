/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | One possible exception across all dyadic scales
@Nerfvuoefvbuof with Codex

Partial result. See Separation.md for the quantifiers and the remaining problem.
-/
import Erdos161Twins
open Finset Transfer161 Local161 Rows161 Match161 Twin161
open scoped Classical

namespace Separate161

variable {n t A s v : ℕ} {c : Col n} {b : Bool}
  {S₁ S₂ S₃ S₄ : Edge t} {F₁ F₂ F₃ F₄ : Pattern t}

lemma chain {M₁ M₂ M₃ Z x y z w U : ℕ} (hz : 0 < Z)
    (start : M₁ ≤ 2^U * Z)
    (step₁ : M₂ * 2^x ≤ M₁ * 2^y)
    (step₂ : M₃ * 2^(2*y) ≤ M₂ * 2^z)
    (last : 2^w * Z ≤ M₃) : x + y + w ≤ U + z := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Z * 2^y by positivity)
  calc
    _ = ((2^w * Z) * 2^(2*y)) * 2^x := by
      rw [pow_add, pow_add, two_mul, pow_add]
      ac_rfl
    _ ≤ M₃ * 2^(2*y) * 2^x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ last)
    _ ≤ M₂ * 2^z * 2^x := Nat.mul_le_mul_right _ step₂
    _ = M₂ * 2^x * 2^z := by ac_rfl
    _ ≤ M₁ * 2^y * 2^z := Nat.mul_le_mul_right _ step₁
    _ ≤ (2^U * Z) * 2^y * 2^z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ start)
    _ = _ := by rw [pow_add]; ac_rfl

/-- Account for both early optimizers when charging the third scale. -/
lemma three (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (p : Best (tuples n t) c b (2^s) (2^A) S₁ F₁)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S₂ F₂)
    (r : Best (tuples n t) c b (2^v) (2^A) S₃ F₃) :
    s*holes S₁ F₁ + s*holes S₂ F₂ + 3*(v*holes S₃ F₃) ≤ A*t+1 + 2*s*holes S₃ F₃ := by
  let W := tuples n t
  let X := keep W c b F₃
  let Z := (n-t+1)^t
  have hZ : 0 < Z := by unfold Z; positivity
  have htn : t ≤ n := by nlinarith
  have hw : 0 < W.card := by
    unfold W
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  have hx : 0 < X.card := mass_pos hw (by positivity) r
  have lower : 2^(3*(v*holes S₃ F₃)) * Z ≤ 2^(A*S₃.card) * X.card :=
    project_bound S₃ F₃ X hx (loom _ hx) (Match161.drop r)
  have upper : 2^(A*S₁.card) * (keep W c b F₁).card ≤ 2^(A*t+1) * Z := by
    have sz : S₁.card ≤ t := by simpa using card_le_univ S₁
    rw [pow_add, pow_one, mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A sz))
      ((card_filter_le ..).trans (workspace ht hn))
  have h₁ := p.2 S₂ F₂ q.1
  have h₂ := q.2 S₃ F₃ r.1
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h₁ h₂
  rw [Nat.mul_assoc 2 s (holes S₂ F₂)] at h₂
  exact chain hZ upper h₁ h₂ lower

/-- A tradeoff for any two starts separated by a factor of at least two.
    The choices at a shared price may disagree. -/
theorem trade (ht : 0 < t) (hn : 2*t^2 ≤ n) (hv : 2*s ≤ v)
    (p : Best (tuples n t) c b (2^s) (2^A) S₁ F₁)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S₂ F₂)
    (r : Best (tuples n t) c b (2^v) (2^A) S₃ F₃)
    (w : Best (tuples n t) c b (2^(2*v)) (2^A) S₄ F₄) :
    6*(s*holes S₁ F₁ + 2*s*holes S₂ F₂) +
      5*(v*holes S₃ F₃ + 2*v*holes S₄ F₄) ≤ 6*(A*t+1) := by
  have h₁ := pay_two ht hn p q
  have h₂ := three ht hn p q r
  have h₃ := three ht hn p q w
  have a := Nat.mul_le_mul_right (holes S₃ F₃) hv
  have b := Nat.mul_le_mul_right (holes S₄ F₄) hv
  rw [Nat.mul_assoc 5] at h₁
  rw [Nat.mul_assoc 2 v] at h₃
  rw [Nat.mul_assoc 2 s, Nat.mul_assoc 2 v]
  omega

end Separate161

open Finset Transfer161 Local161 Rows161 Match161 Twin161
open scoped Classical
namespace Separate161

variable {n t A s v : ℕ} {c : Col n} {b : Bool}

noncomputable def pair (n t A s : ℕ) (c : Col n) (b : Bool)
    (S S' : Edge t) (F F' : Pattern t) : ℝ :=
  (s:ℝ)*imbalance (tuples n t) c b (2^s) (2^A) S F +
  2*s*imbalance (tuples n t) c b (2^(2*s)) (2^A) S' F'

lemma pair_le (S S' : Edge t) (F F' : Pattern t) :
    pair n t A s c b S S' F F' ≤ (↑(s*holes S F + 2*s*holes S' F' : ℕ) : ℝ) := by
  have h₁ := imbalance_le (tuples n t) c b (2^s) (2^A) S F
  have h₂ := imbalance_le (tuples n t) c b (2^(2*s)) (2^A) S' F'
  unfold pair
  push_cast
  gcongr

theorem trade_q {S₁ S₂ S₃ S₄ : Edge t} {F₁ F₂ F₃ F₄ : Pattern t}
    (ht : 0 < t) (hn : 2*t^2 ≤ n) (hv : 2*s ≤ v)
    (p : Best (tuples n t) c b (2^s) (2^A) S₁ F₁)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S₂ F₂)
    (r : Best (tuples n t) c b (2^v) (2^A) S₃ F₃)
    (w : Best (tuples n t) c b (2^(2*v)) (2^A) S₄ F₄) :
    6 * pair n t A s c b S₁ S₂ F₁ F₂ + 5 * pair n t A v c b S₃ S₄ F₃ F₄ ≤
      6 * ((A:ℝ)*t+1) := by
  have hz := trade ht hn hv p q r w
  calc
    _ ≤ 6*(↑(s*holes S₁ F₁ + 2*s*holes S₂ F₂ : ℕ) : ℝ) +
        5*(↑(v*holes S₃ F₃ + 2*v*holes S₄ F₄ : ℕ) : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (pair_le ..) (by norm_num))
        (mul_le_mul_of_nonneg_left (pair_le ..) (by norm_num))
    _ ≤ _ := by exact_mod_cast hz

def Safe (n t A s : ℕ) (c : Col n) (b : Bool) : Prop :=
  ∀ (S S' : Edge t) (F F' : Pattern t),
    Best (tuples n t) c b (2^s) (2^A) S F →
    Best (tuples n t) c b (2^(2*s)) (2^A) S' F' →
    11 * pair n t A s c b S S' F F' ≤ 6*((A:ℝ)*t+1)

theorem either_safe (ht : 0 < t) (hn : 2*t^2 ≤ n) (hv : 2*s ≤ v) :
    Safe n t A s c b ∨ Safe n t A v c b := by
  by_contra! h
  unfold Safe at h
  push Not at h
  obtain ⟨⟨S₁,S₂,F₁,F₂,p,q,h₁⟩,⟨S₃,S₄,F₃,F₄,r,w,h₂⟩⟩ := h
  have hu := trade_q ht hn hv p q r w
  linarith only [h₁,h₂,hu]

/-- One fixed budget for every dyadic start except possibly one.
    The same exceptional index works for all choices of optimizers. -/
theorem one_exception (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (A u : ℕ) (c : Col n) (b : Bool) :
    ∃ j : ℕ, ∀ i : ℕ, i ≠ j → Safe n t A (u*2^i) c b := by
  by_cases h : ∀ i : ℕ, Safe n t A (u*2^i) c b
  · exact ⟨0,fun i _ => h i⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have sep (i k : ℕ) (h : i < k) : 2*(u*2^i) ≤ u*2^k := by
    rw [show 2*(u*2^i) = u*2^(i+1) by rw [pow_succ]; ring]
    exact Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) h)
  refine ⟨j,?_⟩
  intro i hi
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact (either_safe ht hn (sep i j hlt)).resolve_right hj
  · exact (either_safe ht hn (sep j i hgt)).resolve_left hj

end Separate161

#print axioms Separate161.chain
#print axioms Separate161.three
#print axioms Separate161.trade
#print axioms Separate161.trade_q
#print axioms Separate161.either_safe
#print axioms Separate161.one_exception
