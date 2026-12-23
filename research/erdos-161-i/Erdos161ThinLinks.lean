/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Selecting blue cliques from sparse links
@Nerfvuoefvbuof with Codex
-/
import Erdos161Extension

namespace ThinLinks161
open Finset
open scoped Classical
set_option maxHeartbeats 3000000

/-- A common neighborhood with no bad pair, by subtracting a penalty for
    outcomes that have at least one bad pair. -/
theorem clean_draw {I : Type*} (S : Finset I) (size bad : I → ℕ)
    (n m : ℕ) (le : ∀ i ∈ S, size i ≤ n)
    (gap : S.card*m + n * (∑ i ∈ S, bad i) < ∑ i ∈ S, size i) :
    ∃ i ∈ S, bad i = 0 ∧ m < size i := by
  by_contra! h
  have hsum : (∑ i ∈ S, size i) ≤ ∑ i ∈ S, (m + n * bad i) := by
    refine sum_le_sum fun i hi => ?_
    by_cases b : bad i = 0
    · simpa [b] using h i hi b
    · have hn := Nat.mul_le_mul_left n (show 1 ≤ bad i by omega)
      rw [Nat.mul_one] at hn
      exact (le i hi).trans (hn.trans (Nat.le_add_left _ _))
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum
  omega

/-- For a set of retained endpoints, count ordered incident triangles by
    summing the common-neighbor counts on the retained edges. -/
theorem supported_pairs {I : Type*} (E : Finset I) (codeg : I → ℕ)
    (k : ℕ) (h : ∀ e ∈ E, k ≤ codeg e) :
    E.card * k ≤ ∑ e ∈ E, codeg e := by
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum h : (∑ _e ∈ E, k) ≤ ∑ e ∈ E, codeg e)

theorem union_sample {p a z h : ℝ} (hp : 0 < p)
    (hz : 0 ≤ z) (hz' : z ≤ 2*a)
    (hh : p * a^3 < h) : p/8 * z^3 < h := by
  have ht := pow_le_pow_left₀ hz hz' 3
  nlinarith [mul_le_mul_of_nonneg_left ht hp.le]

/-- All forbidden neighbors of a set of up to 21 roles. -/
theorem excluded {I V : Type*} (S : Finset I) (N : I → Finset V)
    (b : ℕ) (hs : S.card ≤ 21) (hd : ∀ x ∈ S, (N x).card ≤ b) :
    (S.biUnion N).card ≤ 21*b := by
  apply card_biUnion_le.trans
  have h : ∑ x ∈ S, (N x).card ≤ ∑ _x ∈ S, b := sum_le_sum hd
  rw [sum_const, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right b hs)

theorem size_after_deletion {v t d : ℝ} (hv : 0 ≤ v) (ht : 7 ≤ t)
    (hd : d ≤ v / t^2) : 21 * d ≤ v/2 := by
  have h := (le_div_iff₀ (by positivity : 0 < t^2)).mp hd
  by_cases hh : d < 0
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left (show (42:ℝ) ≤ t^2 by nlinarith)
      (le_of_not_gt hh)]

/-- Compounding the fractional losses in logarithmic pool size. -/
theorem budget (q a x : ℝ) (hq : 0 ≤ q) (hle : q ≤ 1) (ha : 0 ≤ a)
    (L : ℕ → ℝ) (start : x ≤ L 0)
    (step : ∀ i, q * L i - a ≤ L (i+1)) (i : ℕ) :
    q^i*x - i*a ≤ L i := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ]
    have e := mul_le_mul_of_nonneg_left ih hq
    have f := mul_le_mul_of_nonneg_right hle (show 0 ≤ (i:ℝ)*a by positivity)
    nlinarith [step i]

theorem mass_average {I : Type*} (S : Finset I) (wt cost : I → ℝ) (K : ℝ)
    (hn : ∀ i ∈ S, 0 ≤ wt i) (hwt : 0 < ∑ i ∈ S, wt i)
    (hcost : ∑ i ∈ S, cost i ≤ K * ∑ i ∈ S, wt i)
    (hz : ∀ i ∈ S, wt i ≤ 0 → 0 ≤ cost i) :
    ∃ i ∈ S, 0 < wt i ∧ cost i ≤ K * wt i := by
  by_contra! h
  have hex : ∃ i ∈ S, 0 < wt i := by
    by_contra! hh
    exact (not_le_of_gt hwt) (sum_nonpos hh)
  obtain ⟨i,hi,hpos⟩ := hex
  rw [mul_sum] at hcost
  apply (not_lt_of_ge hcost)
  refine sum_lt_sum ?_ ⟨i,hi,h i hi hpos⟩
  intro j hj
  by_cases hj' : 0 < wt j
  · exact (h j hj hj').le
  · have hj0 := hz j hj (le_of_not_gt hj')
    -- In the use below weights are squared sizes.
    rw [le_antisymm (le_of_not_gt hj') (hn j hj), mul_zero]
    exact hj0

theorem sparse_triangle_cut {d p e : ℝ} (hd : 0 < d)
    (he : e ≤ d^3) (hp' : d ≤ p) : e ≤ d * p^2 := by
  have h := pow_le_pow_left₀ hd.le hp' 2
  nlinarith [mul_le_mul_of_nonneg_left h hd.le]

theorem overlap_recurrence {C δ : ℝ} (hC : 1 ≤ C) (hd : 0 ≤ δ)
    (h : ℕ → ℝ) (h0 : h 0 ≤ 0)
    (step : ∀ i, h (i+1) ≤ C * (h i + δ)) (i : ℕ) :
    h i ≤ (2*C)^i * δ := by
  induction i with
  | zero => simp; linarith
  | succ i ih =>
    have h1 : 1 ≤ (2*C)^i := one_le_pow₀ (by linarith)
    have h2 : δ ≤ (2*C)^i * δ := by nlinarith
    rw [pow_succ]
    nlinarith [step i, mul_le_mul_of_nonneg_left (add_le_add ih h2)
      (show 0 ≤ C by linarith)]

theorem disjoint_count {r a b c τ s : ℝ} (ha : 0 < a) (ht : 0 < τ)
    (hr : 0 ≤ r) (hb : a/2 ≤ b)
    (cs : b^2 ≤ r*c) (charge : τ*c ≤ 2*s*a^2) :
    τ ≤ 8*r*s := by
  have he : τ*(a/2)^2 ≤ τ*(r*c) := by
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (pow_le_pow_left₀ (by linarith) hb 2).trans cs
  have h' := mul_le_mul_of_nonneg_left charge hr
  apply le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
  nlinarith only [he, h']

theorem domain_cost {a b t : ℝ} (t0 : 0 < t) (b0 : 0 ≤ b)
    (h : a ≤ b/(5*t) + b/(40000*t)) : a ≤ b/(4*t) := by
  apply h.trans
  field_simp
  linarith

end ThinLinks161

#print axioms ThinLinks161.clean_draw
#print axioms ThinLinks161.supported_pairs
#print axioms ThinLinks161.union_sample
#print axioms ThinLinks161.excluded
#print axioms ThinLinks161.size_after_deletion
#print axioms ThinLinks161.budget
#print axioms ThinLinks161.mass_average
#print axioms ThinLinks161.sparse_triangle_cut
#print axioms ThinLinks161.overlap_recurrence
#print axioms ThinLinks161.disjoint_count
#print axioms ThinLinks161.domain_cost
