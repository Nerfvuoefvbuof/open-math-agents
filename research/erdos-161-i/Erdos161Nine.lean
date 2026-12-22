/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Replacing the nine vertices by triples
@Nerfvuoefvbuof with Codex

Finite parts of Nine.md. The coloring and extraction arguments are written.
-/
import Erdos161OneTarget

open Finset Local161 Transfer161

namespace Nine161

/-- At least half the fiber mass comes from fibers at least half the mean.
    The input lower bound on large fibers is deliberately linear in x. -/
theorem fiber_mass {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (p L : ℝ)
    (hp : 0 ≤ p) (hL : 0 ≤ L)
    (avg : (S.card : ℝ)*p ≤ ∑ i ∈ S, x i)
    (hy : ∀ i ∈ S, 0 ≤ y i)
    (large : ∀ i ∈ S, p/2 ≤ x i → L*x i ≤ y i) :
    (S.card : ℝ)*p*L/2 ≤ ∑ i ∈ S, y i := by
  have hh : ∀ i ∈ S, L*(x i-p/2) ≤ y i := by
    intro i hi
    rcases le_total (p/2) (x i) with h | h
    · linarith only [large i hi h, mul_nonneg hL hp]
    · exact (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr h)).trans (hy i hi)
  have hsum := sum_le_sum hh
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_left avg hL]

/-- Large-fiber loss on replacing one entry by an internally red triple. -/
theorem triple {x p : ℝ} (hp : 0 ≤ p) (hx : p/2 ≤ x) :
    p^2/32*x ≤ x^3/8 := by
  have hx' : 0 ≤ x := by linarith
  have h := mul_nonneg (by linarith : 0 ≤ 2*x-p) (by linarith : 0 ≤ 2*x+p)
  linarith only [mul_nonneg hx' h]

/-- The information bound after any number of replacements. -/
theorem step {J I L m D K : ℝ} (hm : 2 ≤ m) (hL : 0 ≤ L)
    (hI : I+L ≤ D*K) (hJ : J ≤ m*I+L) :
    J+L ≤ m*D*K := by
  linarith only [hJ, mul_le_mul_of_nonneg_left hI (by linarith : 0 ≤ m),
    mul_nonneg (sub_nonneg.mpr hm) hL]

theorem counts :
    (9:ℕ)*3 = 27 ∧ 3^9 = (19683:ℕ) ∧
    Nat.choose 27 3 = 27*Nat.choose 9 3+9+648 ∧
    78*27 = 648+2*728+2 ∧
    27*Nat.choose 9 3 = 2268 := by decide

/-- Exact density parameters, including a small strictly positive margin. -/
theorem loss {s L I : ℝ} (hs : 0 < s) (hL : 2000000*L ≤ s)
    (hi : 10000*I ≤ s) :
    19683*(I+L) < 199*s/100 := by linarith

/-- Score comparison with one 27-slot pattern and one vacancy per selected pair. -/
theorem budget {t q k d s A w : ℕ} (ht : t = 14*q) (ha : A = 78*s+w)
    (hc : 2*k + d ≤ q) :
    A*(k+14*d)+s*(648*k+364*(q-(2*k+d)))+2*s*k =
      26*s*t+728*s*d+w*(k+14*d) := by
  have he : q = q-(2*k+d)+(2*k+d) := (Nat.sub_add_cancel hc).symm
  rw [ht,ha]
  linarith only [congrArg (fun u : ℕ => 364*s*u) he]

def C (n : ℕ) := n*(n-1)/2
def H (n : ℕ) := n*(n-1)*(n-2)/6

/-- x singletons, y pairs, z internally red triples.
    Tr is the number of triples meeting three different roles. -/
def valid (k edges x y z : ℕ) : Bool :=
  let v := x+2*y+3*z
  let tr := H v - (y*(v-2) + z*(3*(v-3)+1))
  let req := (edges*tr+H k-1)/(H k) + z
  let D := 2^y * 3^z
  decide (k = x+y+z ∧ 19 ≤ v ∧ v ≤ 28 ∧ D ≤ 19683 ∧
    (k-1)*D ≤ 157464 ∧
    (k-1)*D + 1600 + 80000*(1456+H v) ≤ 80000*(78*v+req) ∧
    (H v + 1456)*H k < (78*v+z)*H k + edges*tr)

def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(9,84,0,0,9),(10,117,0,5,5),(11,156,0,8,3),(12,201,0,11,1),
   (13,254,0,13,0),(14,319,1,13,0),(15,395,3,12,0),(16,481,5,11,0),
   (17,579,8,9,0),(18,688,10,8,0),(19,809,12,7,0),(20,942,14,6,0),
   (21,1088,17,4,0),(22,1247,19,3,0),(23,1420,21,2,0),(24,1606,23,1,0),
   (25,1807,25,0,0),(26,2029,26,0,0),(27,2276,27,0,0),(28,2549,28,0,0)]

theorem profiles :
    rows.all (fun ⟨k,e,x,y,z⟩ => valid k e x y z) = true := by decide +kernel

/-- A tripling has enough choices even at the smallest allowed fiber. -/
theorem distinct3 {a b : ℝ} (ha : 4 ≤ a) (hb : a ≤ b) :
    a^3 * (b-1)*(b-2) ≤ 4*a*(a-1)*(a-2)*b^2 := by
  have hp : 0 ≤ a := by linarith
  have h1 : (b-1)*(b-2) ≤ b^2 := by nlinarith
  have h2 : a^2 ≤ 4*(a-1)*(a-2) := by nlinarith
  calc
    _ = a^3 * ((b-1)*(b-2)) := by ring
    _ ≤ a^3 * b^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ a*b^2 by positivity)]

/-- Combining two parity-class competitors with the first price ceiling. -/
theorem parity {q k E : ℝ} (h : (1456+1/100)*k ≤ 728*q+E) :
    q/2 ≤ 145601*(q/2-k)+100*E := by linarith

end Nine161

#print axioms Nine161.fiber_mass
#print axioms Nine161.triple
#print axioms Nine161.step
#print axioms Nine161.counts
#print axioms Nine161.loss
#print axioms Nine161.budget
#print axioms Nine161.profiles
#print axioms Nine161.distinct3
#print axioms Nine161.parity
