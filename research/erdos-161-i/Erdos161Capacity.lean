/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Capacity of simultaneous replacement laws
@Nerfvuoefvbuof with Codex

See Capacity.md. This checks finite inequalities after choosing the
two update laws. The probabilistic construction is a written argument.
-/
import Erdos161Equality

open Finset
namespace Capacity161

/-- Here c counts positions in complete components, d those in big
    noncomplete classes, l those in small classes and m the remainder. -/
theorem weights {c d l m r : ℝ} (hd : 0 ≤ d) (hs : 2*d ≤ l)
    (hr : c/14 + l/7 + m/13 ≤ r) :
    (c+d+l+m)/14 + (d+l+m)/182 ≤ r := by linarith

/-- At any vertex v the available weights sum to at most one. -/
theorem fiber_square {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a z : ι → ℝ) (J : Fin n → Finset ι)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ v, ∑ i ∈ J v, a i ≤ 1)
    (hz : ∀ i, ((univ.filter fun v => i ∈ J v).card : ℝ) * z i = 1) :
    (∑ v, (∑ i ∈ J v, a i * z i)^2) ≤ ∑ i, a i * z i := by
  have point (v : Fin n) :
      (∑ i ∈ J v, a i * z i)^2 ≤ ∑ i ∈ J v, a i * (z i)^2 := by
    let u := ∑ i ∈ J v, a i * z i
    have h : 0 ≤ ∑ i ∈ J v, (a i * (z i)^2 - 2*u*(a i*z i) + a i*u^2) :=
      sum_nonneg fun i _ => by
        nlinarith only [mul_nonneg (ha i) (sq_nonneg (z i - u))]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at h
    change u^2 ≤ _
    change 0 ≤ _ - 2*u*u + _ at h
    nlinarith only [h,mul_le_mul_of_nonneg_right (hw v) (sq_nonneg u)]
  refine (sum_le_sum fun v _ => point v).trans ?_
  have hrow (v : Fin n) :
      (∑ i ∈ J v, a i * (z i)^2) = ∑ i, if i ∈ J v then a i * (z i)^2 else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hrow]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact le_of_eq (by linarith only [congrArg (fun r => a i * z i * r) (hz i)])

/-- The capacity inequality in a single paired state. -/
lemma state {n : ℕ} (hn : 0 < n) (f g : Fin n → ℝ) (R : ℝ)
    (hr : ∑ v, (f v + g v) = R) :
    R^2 - 2*R*(∑ v, min (f v) (g v)) ≤
      n * ∑ v, ((f v)^2 + (g v)^2) := by
  have pt (v : Fin n) :
      2*R*(n:ℝ)*(f v + g v) - 2*R*n*min (f v) (g v) ≤
      R^2 + (n:ℝ)^2*((f v)^2+(g v)^2) := by
    rcases le_total (f v) (g v) with h | h
    · rw [min_eq_left h]
      nlinarith only [sq_nonneg (R - n*g v),sq_nonneg ((n:ℝ)*f v)]
    · rw [min_eq_right h]
      nlinarith only [sq_nonneg (R - n*f v),sq_nonneg ((n:ℝ)*g v)]
  have h := sum_le_sum (s := univ) fun v _ => pt v
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hr] at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0:ℝ) < n)
  linarith only [h]

/-- Average over paired states. The gain controls the overlap, and its
    mean is nonpositive by the choice of coupling. -/
theorem simultaneous {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 0 < n)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (f g : Ω → Fin n → ℝ) (gain : Ω → ℝ) (R K D B : ℝ)
    (hr : 0 < R) (hd : 0 < D)
    (hm : ∀ x, ∑ v, (f x v + g x v) = R)
    (ho : ∀ x, ∑ v, min (f x v) (g x v) ≤ gain x + B)
    (hopt : ∑ x, p x * gain x ≤ 0)
    (h2 : D * (∑ x, p x * ∑ v, ((f x v)^2 + (g x v)^2)) ≤ R*K) :
    D * (R - 2*B) ≤ n * K := by
  have pt (x : Ω) :
      (R^2 - 2*R*(B))*p x - (2*R)*(p x*gain x) ≤
      n * (p x * ∑ v, ((f x v)^2 + (g x v)^2)) := by
    have h := state hn (f x) (g x) R (hm x)
    have h' := mul_le_mul_of_nonneg_left (ho x) (by positivity : 0 ≤ 2*R)
    linarith only [mul_le_mul_of_nonneg_left h (hp x),mul_le_mul_of_nonneg_left h' (hp x)]
  have h := sum_le_sum (s := univ) fun x _ => pt x
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,hs] at h
  have he : R^2 - 2*R*(B) ≤ n * (∑ x, p x * ∑ v, ((f x v)^2 + (g x v)^2)) := by
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos hr.le hopt]
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)]


/-- The maximum intersection follows by counting triples through a
    common vertex, each charged to at least one of the two systems. -/
theorem intersection {m : ℕ} (h : (m-1).choose 2 ≤ 78+78) : m ≤ 19 := by
  by_contra! he
  have hle : 19 ≤ m-1 := by omega
  have hi : Nat.choose 19 2 ≤ (m-1).choose 2 := Nat.choose_le_choose 2 hle
  have : Nat.choose 19 2 ≤ 78+78 := hi.trans h
  contradiction

/-- Allow at most one seventh in the final estimate for finite-size losses. -/
theorem stability {R K D N t e : ℝ} (hn : 0 < N)
    (hcost : D*(R-76/7) ≤ N*K) (ht : t/7+e/182 ≤ R)
    (hsmall : (N-D)*(R-76/7) < N/7) :
    t/7 + e/182 < K+11 := by
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [hcost,hsmall,mul_le_mul_of_nonneg_left ht hn.le]

/-- If K and t/7 are multiples of 64 the additive loss is harmless. -/
theorem grid {K t : ℕ} (hk : 64 ∣ K) (ht : 87360 ∣ t)
    (hle : (t:ℝ)/7 < (K:ℝ) + 11) : t ≤ 7*K := by
  have h : t < 7*K + 77 := by
    have h' : (t:ℝ) < 7*(K:ℝ) + 77 := by linarith
    exact_mod_cast h'
  omega

/-- Incidence weights keep the total weight of all common vertices
    on the two sides below 11/4. Clear the denominator 28*78. -/
theorem common_weight : ∀ i : Fin 20,
    312*i.val + i.val*(156-(i.val-1).choose 2) ≤ 6006 := by decide +kernel

/-- The refined bound excludes saturation on the larger of the two
    consecutive multiples of 70 used in the written argument. -/
theorem next_size {N D K t : ℝ} (hn : 0 < N)
    (hcost : D*(t/7-2*(11/4)) ≤ N*K)
    (hsmall : (N-D)*(t/7-2*(11/4)) < N/2) : t < 7*(K+6) := by
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [hcost,hsmall]

end Capacity161

#print axioms Capacity161.common_weight
#print axioms Capacity161.next_size

#print axioms Capacity161.intersection
#print axioms Capacity161.stability
#print axioms Capacity161.grid

#print axioms Capacity161.weights
#print axioms Capacity161.fiber_square
#print axioms Capacity161.state
#print axioms Capacity161.simultaneous
