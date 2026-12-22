/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Finite calculations for Tags.md and Destinations.md
@Nerfvuoefvbuof with Codex

The probabilistic and asymptotic arguments are written proofs.
-/
import Erdos161Batches

open Finset Local161 Transfer161
open scoped Classical
namespace Tags161

/-- A removal step has a missing internal edges and b boundary edges.
    The sum of the degrees on the removed vertices is at least c(c-1). -/
theorem removal (c a b : ℝ)
    (h : c*(c-1) ≤ 2*(c*(c-1)/2-a)+b) :
    2*a ≤ b ∧ c*(c-1)/2+b/2 ≤ c*(c-1)/2-a+b := by
  constructor <;> linarith

/-- Squared size deviations and boundary edges are paid for by the
    excess over the lower estimate. -/
theorem deviations {ι : Type*} (I : Finset ι) (c b : ι → ℝ)
    (e D : ℝ)
    (he : ∑ i ∈ I, (c i*(c i-1)/2+b i/2) ≤ e) :
    (∑ i ∈ I, (c i-D)^2) + (∑ i ∈ I, b i) ≤
      2*e+(1-2*D)*(∑ i ∈ I, c i)+I.card*D^2 := by
  calc
    _ = 2*(∑ i ∈ I, (c i*(c i-1)/2+b i/2))+
        (1-2*D)*(∑ i ∈ I, c i)+I.card*D^2 := by
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib,
          ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith

theorem profit {g ξ k n R z loss : ℝ}
    (hg : 0 < g) (hR : R ≤ (g-ξ/2)*k) (hz : n+k-loss ≤ z) :
    n-loss+ξ*k/(2*g) ≤ z-R/g := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hz hg.le]

theorem disagreement (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    |(if 1/2 ≤ p then (1:ℝ) else 0)-p| ≤ 2*p*(1-p) := by
  split
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_nonpos (by linarith)]
    nlinarith

/-- Every red completion of a pair unmarked by a second drawing which
    was not missed outright must be adjacent to an endpoint. -/
theorem completions {ι : Type*} [DecidableEq ι] (R X Y : Finset ι)
    {D : ℕ} (hr : R ⊆ X ∪ Y) (hx : X.card ≤ 2*D) (hy : Y.card ≤ 2*D) :
    R.card ≤ 4*D := by
  have hc := (card_le_card hr).trans (card_union_le X Y)
  omega

/-- Four saved omissions in each of k blocks.
    This uses the original optimum, with no asymptotic rounding. -/
theorem four {n t A s w C d k : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {F H : Pattern t} {U : Edge t}
    (hw : 0 < W.card)
    (p : Best W c b (2^s) (2^A) univ F) (he : holes univ F = 26*t)
    (hH : H ⊆ U.powersetCard 3)
    (hc : W.card ≤ 2^C * (keep W c b H).card)
    (hu : U.card + 14*d = t) (hh : holes U H + 364*d + 4*k ≤ 26*t)
    (ha : A = 78*s+w) :
    4*s*k ≤ 4*s*(182*d)+14*w*d+C := by
  have h := Sparse161.competing hw p he hH hc hu hh
  rw [ha] at h
  linarith only [h]

theorem twelve {n t A s w C d k : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {F H : Pattern t} {U : Edge t}
    (hw : 0 < W.card)
    (p : Best W c b (2^s) (2^A) univ F) (he : holes univ F = 26*t)
    (hH : H ⊆ U.powersetCard 3)
    (hc : W.card ≤ 2^C * (keep W c b H).card)
    (hu : U.card + 14*d = t) (hh : holes U H + 364*d + 12*k ≤ 26*t)
    (ha : A = 78*s+w) :
    12*s*k ≤ 728*s*d+14*w*d+C := by
  have h := Sparse161.competing hw p he hH hc hu hh
  rw [ha] at h
  linarith only [h]

theorem density_gap {ε : ℝ} (hp : 0 < ε) :
    (1-ε)*(1+ε/10) < (1-ε/10)^2 := by nlinarith [sq_nonneg ε]

theorem overloaded {u m err p q : ℝ} (hp : 0 < p)
    (hm : 61*u ≤ m) (h : 3*p*q*m ≤ 182*p*u+3*err) :
    p*(183*q-182)*m ≤ 183*err := by
  linarith only [h, mul_le_mul_of_nonneg_left hm hp.le]

end Tags161

#print axioms Tags161.removal
#print axioms Tags161.deviations
#print axioms Tags161.profit
#print axioms Tags161.disagreement
#print axioms Tags161.completions
#print axioms Tags161.four
#print axioms Tags161.twelve
#print axioms Tags161.density_gap
#print axioms Tags161.overloaded
