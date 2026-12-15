import Leaf

/-!
# Integrating a family of thinning inequalities

For n successful alternatives the probability of winning a fresh
priority ordering is the integral of (1−t)^n over the unit interval.
The induction integrates one coordinate at a time. It allows arbitrary
dependence between the numbers of successful alternatives.
-/

namespace Erdos77Bounds
open Finset Real MeasureTheory

/-- The one-variable priority average at intensity r. -/
noncomputable def leafKernel (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (-(r*t))

@[fun_prop] theorem leafKernel_continuous : Continuous leafKernel := by
  unfold leafKernel
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r t : ℝ => Real.exp (-(r*t))) (by unfold Function.uncurry; fun_prop) 0 1

theorem leafKernel_nonneg (r : ℝ) : 0 ≤ leafKernel r :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => (Real.exp_pos _).le

theorem leafKernel_antitone : Antitone leafKernel := by
  intro a b hab
  unfold leafKernel
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab ht.1))

theorem leafKernel_le_one {r : ℝ} (hr : 0 ≤ r) : leafKernel r ≤ 1 := by
  simpa [leafKernel] using leafKernel_antitone hr

theorem leafKernel_average (r : ℝ) :
    (∫ t in (0 : ℝ)..1, leafKernel (r*t)) = g r := rfl

theorem thinning_power_integral (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (1-t)^n) = 1 / (1+(n:ℝ)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1,
    sub_self, sub_zero, integral_pow]
  simp [add_comm]

variable {Ω α : Type*} [Fintype Ω]

private theorem average_coordinate (p k : Ω → ℝ) (n : Ω → ℕ) (C r K : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,
        (∑ ω, p ω * (1-t)^(n ω) * k ω) ≤ C * Real.exp (-(r*t)) * K) :
    (∑ ω, p ω * (1 / (1 + (n ω:ℝ))) * k ω) ≤ C * leafKernel r * K := by
  have havg : (∫ t in (0:ℝ)..1, ∑ ω, p ω * (1-t)^(n ω) * k ω) ≤
      (∫ t in (0:ℝ)..1, C * Real.exp (-(r*t)) * K) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) h
  rw [intervalIntegral.integral_finsetSum
    (f := fun ω t => p ω * (1-t)^(n ω) * k ω)
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)] at havg
  simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    thinning_power_integral] at havg
  exact havg

/-- A uniform family of thinning bounds gives the joint reciprocal
estimate with a product of averaged exponential factors. -/
theorem integrated_thinning (A : Finset α) (p : Ω → ℝ) (n : Ω → α → ℕ)
    (r : α → ℝ) (C : ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (h : ∀ θ : α → ℝ, (∀ a, θ a ∈ Set.Icc (0:ℝ) 1) →
      (∑ ω, p ω * ∏ a ∈ A, (1-θ a)^(n ω a)) ≤
        C * ∏ a ∈ A, Real.exp (-(r a * θ a))) :
    (∑ ω, p ω * ∏ a ∈ A, (1:ℝ)/(1+(n ω a:ℝ))) ≤
      C * ∏ a ∈ A, leafKernel (r a) := by
  classical
  induction A using Finset.induction_on generalizing p C with
  | empty => exact h (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  | @insert i A hi ih =>
    simp only [prod_insert hi, ← mul_assoc]
    apply average_coordinate p (fun ω => ∏ a ∈ A, (1:ℝ)/(1+(n ω a:ℝ)))
      (fun ω => n ω i) C (r i) (∏ a ∈ A, leafKernel (r a))
    intro t ht
    apply ih (fun ω => p ω * (1-t)^(n ω i)) (C * Real.exp (-(r i * t)))
      (fun ω => mul_nonneg (hp ω) (pow_nonneg (sub_nonneg.mpr ht.2) _))
    intro θ hθ
    let ψ (a : α) := if a = i then t else θ a
    have hψ : ∀ a, ψ a ∈ Set.Icc (0:ℝ) 1 := by
      intro a
      unfold ψ
      split
      · exact ht
      exact hθ a
    have he (a : α) (ha : a ∈ A) : ψ a = θ a :=
      if_neg (ne_of_mem_of_not_mem ha hi)
    have hleft (ω : Ω) :
        (∏ a ∈ A, (1-ψ a)^(n ω a)) = ∏ a ∈ A, (1-θ a)^(n ω a) :=
      prod_congr rfl fun a ha => by rw [he a ha]
    have hright : (∏ a ∈ A, Real.exp (-(r a * ψ a))) =
        ∏ a ∈ A, Real.exp (-(r a * θ a)) :=
      prod_congr rfl fun a ha => by rw [he a ha]
    have hψi : ψ i = t := if_pos rfl
    simpa only [prod_insert hi, hψi, hleft, hright, ← mul_assoc] using h ψ hψ

end Erdos77Bounds

#print axioms Erdos77Bounds.integrated_thinning
