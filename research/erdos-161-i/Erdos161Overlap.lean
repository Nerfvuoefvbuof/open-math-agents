/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Overlapping main groups
@Nerfvuoefvbuof with Codex

See Overlap.md. These arithmetic checks do not construct a Ramsey counterexample.
-/
import Erdos161Fibers

namespace Overlap161

/-- The offset two test keeps integer prices. -/
theorem residue (j : ℕ) : 2^(156*j+1) % 30 = 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 156*(j+1)+1 = 156*j+1+156 by omega, pow_add,Nat.mul_mod,ih]
    decide

theorem two {K : ℕ} (h : K % 30 = 2) :
    210 ∣ 7*(K-2) ∧ 7*(K-2) + 14 = 7*K := by omega

/-- Bernoulli's inequality for the ratio of the special and ordinary
    placement factors. -/
theorem vacancies (z : ℕ) (x : ℝ) (hx : -1 ≤ x) :
    1 + (z:ℝ)*x ≤ (1+x)^z := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith)
    linarith only [h, mul_nonneg (Nat.cast_nonneg z : (0:ℝ) ≤ z) (sq_nonneg x)]

/-- The concrete choice of a half-sized ordinary group and a
    shared group with mass factor sixteen. -/
theorem strict : (13:ℝ)/(7*(1/2))-2+2/16 < 2 := by norm_num

theorem separation {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (13/14)*(1/x+1/y) ≤ 4) (h₂ : y ≤ 8/15) :
    (104:ℝ)/253 ≤ x ∧ 13/28 ≤ max x y := by
  have hb : 15/8 ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
  constructor
  · have half : 1/x ≤ 253/104 := by linarith
    rw [div_le_iff₀ hx] at half
    linarith
  · by_contra! hh
    obtain ⟨ha,hb'⟩ := max_lt_iff.mp hh
    have ha' : (28:ℝ)/13 < 1/x := (lt_div_iff₀ hx).mpr (by linarith)
    have hb'' : (28:ℝ)/13 < 1/y := (lt_div_iff₀ hy).mpr (by linarith)
    linarith

theorem interval :
    (13:ℝ)/(7*(8/15))-2 = 83/56 ∧ (83:ℝ)/56-2019/1400 = 1/25 := by norm_num

end Overlap161

#print axioms Overlap161.residue
#print axioms Overlap161.two
#print axioms Overlap161.vacancies
#print axioms Overlap161.strict
#print axioms Overlap161.separation
#print axioms Overlap161.interval
