/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Replacement graphs for complete groups
@Nerfvuoefvbuof with Codex

See Fibers.md for the written argument and the scope of these finite checks.
-/
import Erdos161Boundary

open Finset
namespace Fibers161

/-- The slopes of the intersection potential, in thousandths. -/
def slope : ℕ → ℕ
  | 0 | 1 => 1000
  | 2 => 633
  | 3 => 302
  | 4 => 153
  | 5 => 90
  | 6 => 58
  | 7 => 38
  | 8 => 24
  | 9 => 11
  | _ => 0

/-- Upper bounds on common-draw rates, in fourteenths.
    The first two entries are unused since the slope is one. -/
def cap : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 28
  | 3 => 15
  | _ => 14

theorem table : ∀ m : Fin 15, slope m.val ≤ 1000 ∧
    slope m.val ≤ slope (m.val-1) ∧
    (1000 - slope m.val)*cap m.val + 2*m.val*slope (m.val-1) ≤ 14280 := by
  decide +kernel

theorem drift (m : Fin 15) (o gain : ℝ)
    (hcap : 2 ≤ m.val → 14*o ≤ cap m.val)
    (hg : (slope m.val : ℝ)*o - m.val*(slope (m.val-1) : ℝ)/7 ≤ 1000*gain) :
    o ≤ gain + 51/50 := by
  obtain ⟨ha,_,h⟩ := table m
  have hc : ((1000:ℝ) - slope m.val)*cap m.val +
      2*m.val*(slope (m.val-1) : ℝ) ≤ 14280 := by
    have h' : (↑((1000 - slope m.val)*cap m.val +
      2*m.val*slope (m.val-1) : ℕ) : ℝ) ≤ 14280 := by exact_mod_cast h
    push_cast [Nat.cast_sub ha] at h'
    exact h'
  by_cases hh : 2 ≤ m.val
  · have hp : 0 ≤ (1000:ℝ) - slope m.val := sub_nonneg.mpr (by exact_mod_cast ha)
    linarith only [hc,hg,mul_le_mul_of_nonneg_left (hcap hh) hp]
  · have h0 : m.val = 0 ∨ m.val = 1 := by omega
    rcases h0 with h0 | h0 <;> rw [h0] at hg <;> norm_num [slope] at hg <;> linarith

/-- Each row of the symmetric update has sum one. Summing the
    arithmetic-geometric mean inequality controls its total energy. -/
theorem energy {ι : Type*} [Fintype ι] (p : ι → ι → ℝ) (t : ι → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i j, p i j = p j i)
    (hr : ∀ i, ∑ j, p i j = 1) :
    (∑ i, ∑ j, p i j * t i * t j) ≤ ∑ i, t i ^ 2 := by
  have half : (∑ i, ∑ j, p i j * t i ^ 2) = ∑ i, t i ^ 2 := by
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,hr,one_mul]
  have other : (∑ i, ∑ j, p i j * t j ^ 2) = ∑ i, t i ^ 2 := by
    rw [sum_comm,← half]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ =>
      show 2 * (p i j * t i * t j) ≤ p i j * t i ^ 2 + p i j * t j ^ 2 from by
        linarith only [mul_nonneg (hp i j) (sq_nonneg (t i-t j))]
  simp only [sum_add_distrib,← mul_sum] at h
  linarith only [h,half,other]

/-- Combine the weighted nonedge estimate and the lower bound on
    every scaling factor. Here u is the square of their sum divided
    by the number of vertices, and e is the unweighted deficit. -/
theorem gain {r u e : ℝ} (hr : 0 < r) (hu : u ≤ 1)
    (h₁ : 13*u ≤ r*e) (h₂ : 1-u ≤ 14*u*e) (he : 0 ≤ e) :
    13/(r+182) ≤ e := by
  rw [div_le_iff₀ (by linarith : 0 < r+182)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu he]

/-- A small enough monochromatic probability at the two target
    sizes would contradict this reciprocal inequality. -/
theorem both {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (13/14)*(1/x+1/y) ≤ c + 51/25)
    (h₁ : x ≤ 8/15) (h₂ : y ≤ 8/15) :
    (2019:ℝ)/1400 ≤ c := by
  have ha : 15/8 ≤ 1/x := (le_div_iff₀ hx).mpr (by linarith)
  have hb : 15/8 ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
  linarith

theorem smaller {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (13/14)*(1/x+1/y) ≤ 4 + 51/25) (h₂ : y ≤ 8/15) :
    (2600:ℝ)/12037 ≤ x ∧ 325/1057 ≤ max x y := by
  have hb : 15/8 ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
  constructor
  · have half : 1/x ≤ 12037/2600 := by linarith
    rw [div_le_iff₀ hx] at half
    linarith
  · by_contra! hh
    obtain ⟨ha,hb'⟩ := max_lt_iff.mp hh
    have ha' : (1057:ℝ)/325 < 1/x := (lt_div_iff₀ hx).mpr (by linarith)
    have hb'' : (1057:ℝ)/325 < 1/y := (lt_div_iff₀ hy).mpr (by linarith)
    linarith

end Fibers161

#print axioms Fibers161.table
#print axioms Fibers161.drift
#print axioms Fibers161.energy
#print axioms Fibers161.gain
#print axioms Fibers161.both
#print axioms Fibers161.smaller
