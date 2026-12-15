import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent priorities on alternative witnesses

The data may have any distribution. It suffices to retain their finite vector
of test results. For a given outcome w, q w i is zero for a failed test and
is the independent retention probability for a passed test.
-/

namespace Erdos77Bounds
open Real Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  (p : Ω → ℝ) (q : Ω → ι → ℝ)

noncomputable def noMarked (t : ℝ) :=
  ∑ w, p w * ∏ i, (1 - t * q w i)

noncomputable def contribution (i : ι) (t : ℝ) :=
  ∑ w, p w * ((∏ j ∈ univ.erase i, (1 - t * q w j)) * q w i)

theorem noMarked_deriv (t : ℝ) :
    HasDerivAt (noMarked p q) (-(∑ i, contribution p q i t)) t := by
  have hw (w : Ω) :
      HasDerivAt (fun u : ℝ => p w * ∏ i, (1 - u * q w i))
        (p w * (∑ i, (∏ j ∈ univ.erase i, (1 - t * q w j)) * (-q w i))) t := by
    apply HasDerivAt.const_mul
    have h (i : ι) (_ : i ∈ (univ : Finset ι)) :
        HasDerivAt (fun u : ℝ => 1 - u * q w i) (-q w i) t := by
      simpa using (((hasDerivAt_id' t).mul_const (q w i)).const_sub 1)
    simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd
      (f := fun i u => 1 - u * q w i) (f' := fun i => -q w i) h
  unfold noMarked contribution
  rw [sum_comm]
  simpa only [mul_neg, sum_neg_distrib, mul_sum] using
    (HasDerivAt.fun_sum (u := (univ : Finset Ω))
      (A := fun w u => p w * ∏ i, (1 - u * q w i))
      (A' := fun w => p w * ∑ i, (∏ j ∈ univ.erase i, (1 - t * q w j)) * (-q w i))
      (fun w _ => hw w))

/-- A local planting estimate is needed only while the probability of no
marked success is still above the claimed endpoint. -/
theorem thinning (hp : ∀ w, 0 ≤ p w) (hq : ∀ w i, q w i ∈ Set.Icc (0 : ℝ) 1)
    (a : ℝ)
    (hplant : ∀ t ∈ Set.Icc (0 : ℝ) 1, noMarked p q 0 * exp (-a) < noMarked p q t →
      a * noMarked p q t ≤ ∑ i, contribution p q i t) :
    noMarked p q 1 ≤ noMarked p q 0 * exp (-a) := by
  by_contra! hbad
  have hmin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      noMarked p q 1 ≤ noMarked p q t := by
    apply sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (hp w)
    apply prod_le_prod
    · intro i _
      simpa using sub_nonneg.mpr (hq w i).2
    · intro i _
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right ht.2 (hq w i).1) _
  let f := fun t => noMarked p q t * exp (t*a)
  let df := fun t => (-(∑ i, contribution p q i t)) * exp (t*a) +
    noMarked p q t * (exp (t*a) * a)
  have hd (t : ℝ) : HasDerivAt f (df t) t := by
    have he : HasDerivAt (fun u : ℝ => exp (u*a)) (exp (t*a) * a) t := by
      simpa using ((hasDerivAt_id' t).mul_const a).exp
    exact (noMarked_deriv p q t).mul he
  have hm : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).hasDerivWithinAt
    · intro t h
      have ht := interior_subset h
      have hh := hplant t ht (hbad.trans_le (hmin t ht))
      have := mul_le_mul_of_nonneg_right hh (exp_pos (t*a)).le
      unfold df
      linarith
  have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [f, one_mul, zero_mul, exp_zero, mul_one] at h
  rw [exp_neg, ← div_eq_mul_inv] at hbad
  exact (not_lt_of_ge h) ((div_lt_iff₀ (exp_pos a)).mp hbad)

end Erdos77Bounds

#print axioms Erdos77Bounds.thinning
