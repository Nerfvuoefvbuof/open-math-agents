/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Sparse errors between groups
@Nerfvuoefvbuof with Codex

Finite checks for Sparse.md. The probabilistic argument is a written proof.
-/
import Erdos161Overlap

open Finset Transfer161 Local161
open scoped Classical
namespace Sparse161

/-- A competing pattern that occurs with probability at least 2^(-C).
    Dropping d whole groups and saving one hole in each of g remaining
    groups cannot be profitable at an optimum with 26t holes. -/
theorem competing {n t A s C d g : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {F H : Pattern t} {U : Edge t}
    (hw : 0 < W.card)
    (p : Best W c b (2^s) (2^A) univ F) (he : holes univ F = 26*t)
    (hH : H ⊆ U.powersetCard 3)
    (hc : W.card ≤ 2^C * (keep W c b H).card)
    (hu : U.card + 14*d = t) (hh : holes U H + 364*d + g ≤ 26*t) :
    s*(364*d+g) ≤ 14*A*d+C := by
  have hcmp := p.2 U H hH
  rw [card_univ, Fintype.card_fin, he, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hcmp
  have hpow : 2^(A*U.card+s*(26*t)) ≤ 2^(C+A*t+s*holes U H) := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      2^(A*U.card+s*(26*t))*W.card ≤
          2^(A*U.card+s*(26*t))*(2^C*(keep W c b H).card) :=
        Nat.mul_le_mul_left _ hc
      _ = 2^C * (2^(A*U.card)*(keep W c b H).card*2^(s*(26*t))) := by
        rw [pow_add]
        ac_rfl
      _ ≤ 2^C * (2^(A*t)*(keep W c b F).card*2^(s*holes U H)) :=
        Nat.mul_le_mul_left _ hcmp
      _ = 2^(C+A*t+s*holes U H)*(keep W c b F).card := by
        rw [pow_add,pow_add]
        ac_rfl
      _ ≤ 2^(C+A*t+s*holes U H)*W.card :=
        Nat.mul_le_mul_left _ (card_filter_le _ _)
  have hcost := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  linarith only [hcost, congrArg (A * ·) hu, Nat.mul_le_mul_left s hh]

theorem no_saving {n t A s C d g : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {F H : Pattern t} {U : Edge t}
    (hw : 0 < W.card)
    (p : Best W c b (2^s) (2^A) univ F) (he : holes univ F = 26*t)
    (hH : H ⊆ U.powersetCard 3)
    (hc : W.card ≤ 2^C * (keep W c b H).card)
    (hu : U.card + 14*d = t) (hh : holes U H + 364*d + g ≤ 26*t)
    (ha : A ≤ 79*s) (hs : C < s) : g ≤ 742*d := by
  have h := competing hw p he hH hc hu hh
  by_contra! hg
  have hge : 742*d+1 ≤ g := by omega
  linarith only [h,hs,Nat.mul_le_mul_left s hge,Nat.mul_le_mul_right d ha]

/-- If each selected row covers at most 1-δ of a column, a column
    with less than δ/2 room pays in ordered pairs of different rows. -/
lemma crowded {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1-δ)
    (hh : 1-δ/2 ≤ ∑ i ∈ I, a i) :
    δ/4 ≤ ∑ i ∈ I, ∑ j ∈ I.erase i, a i * a j := by
  have h1 : (1:ℝ)/2 ≤ ∑ i ∈ I, a i := by linarith
  calc
    δ/4 ≤ (∑ i ∈ I, a i) * (δ/2) := by
      linarith only [mul_le_mul_of_nonneg_right h1 hδ.le]
    _ = ∑ i ∈ I, a i * (δ/2) := sum_mul ..
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (h i hi).1
      linarith only [hh,(h i hi).2,add_sum_erase I a hi]

/-- The sum of the tested dyadic thresholds below a fixed load is
    at most twice that load. -/
lemma scales (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (∑ i ∈ range k, if (2:ℝ)^i ≤ x then (2:ℝ)^i else 0) ≤ 2*x := by
  induction k with
  | zero => simpa using (show 0 ≤ 2*x by positivity)
  | succ k ih =>
    rw [sum_range_succ]
    split
    · rename_i hp
      have h : (∑ i ∈ range k, if (2:ℝ)^i ≤ x then (2:ℝ)^i else 0) ≤
          ∑ i ∈ range k, (2:ℝ)^i := by
        exact sum_le_sum fun i _ => by split <;> first | exact le_rfl | positivity
      have ht : (∑ i ∈ range k, (2:ℝ)^i) + 1 = 2^k := by
        clear h ih hp
        induction k with
        | zero => simp
        | succ k hk => rw [sum_range_succ,pow_succ]; linarith
      linarith
    · simpa using ih

theorem cutoff {ι : Type*} (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j) {k : ℕ} {b : ℝ}
    (h : 2 * ∑ j ∈ J, a j < k*b) :
    ∃ i ∈ range k, (2:ℝ)^i * (J.filter fun j => (2:ℝ)^i ≤ a j).card < b := by
  by_contra! hm
  have lower := sum_le_sum (s := range k) fun i hi => hm i hi
  rw [sum_const,card_range,nsmul_eq_mul] at lower
  have one (i : ℕ) :
      (2:ℝ)^i * (J.filter fun j => (2:ℝ)^i ≤ a j).card =
      ∑ j ∈ J, if (2:ℝ)^i ≤ a j then (2:ℝ)^i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [one] at lower
  rw [sum_comm] at lower
  have upper := sum_le_sum (s := J) fun j hj => scales (a j) (ha j hj) k
  rw [← mul_sum] at upper
  exact (not_le.mpr h) (lower.trans upper)

/-- If a triple can escape deterministic marking, two of its
    three pair probabilities must still be substantial. -/
theorem wedge {a b c δ τ : ℝ} (hd : δ < τ/2)
    (ha : a < 1-τ) (hb : b < 1-τ) (hc : c < 1-τ)
    (hp : 1-δ < a+b+c) :
    (τ/4 ≤ a ∧ τ/4 ≤ b) ∨ (τ/4 ≤ a ∧ τ/4 ≤ c) ∨ (τ/4 ≤ b ∧ τ/4 ≤ c) := by
  by_cases h1 : τ/4 ≤ a
  · by_cases h2 : τ/4 ≤ b
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr (Or.inl ⟨h1,by linarith⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem coefficients : 3*(14:ℝ)^2 * (15/8) = 2205/2 ∧
    3*(14:ℝ)^2 * (3/2) = 882 := by norm_num

end Sparse161

#print axioms Sparse161.competing
#print axioms Sparse161.no_saving
#print axioms Sparse161.crowded
#print axioms Sparse161.scales
#print axioms Sparse161.cutoff
#print axioms Sparse161.wedge
#print axioms Sparse161.coefficients
