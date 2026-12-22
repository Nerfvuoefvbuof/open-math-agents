/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Two prices with a graph covering the red triples
@Nerfvuoefvbuof with Codex
-/
import Erdos161Cycle

namespace Cover161

open Nine161
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def floorBlue (v : ℕ) := max (39*v-582) (78*v-1456)

/-- A lower bound on 3vh from the two thresholds and the graph wedges. -/
def lower (v e : ℕ) : ℕ :=
  max (3*v*floorBlue v) ((3*v*H v+4*e^2) - ((3*v*(v-2)+2*v)*e))

theorem lower_ok {v e h : ℕ}
    (h39 : 39*v ≤ 582+h) (h78 : 78*v ≤ 1456+h)
    (hw : 3*v*H v + 4*e^2 ≤ 3*v*h + (3*v*(v-2)+2*v)*e) :
    lower v e ≤ 3*v*h := by
  have hm : floorBlue v ≤ h := by unfold floorBlue; omega
  have hb := Nat.mul_le_mul_left (3*v) hm
  unfold lower
  omega

/-- u is positive and capped where the potential becomes constant. -/
def test (D S v u e : ℕ) : Bool :=
  decide (3*v*(D*(v+u)) ≤ 3*v*(S+H u+u*e)+lower v e)

theorem first : ∀ v : Fin 16, ∀ u : Fin 13, ∀ e : Fin 79,
    test 78 1456 (v.val+13) (u.val+1) e.val = true := by decide +kernel

theorem second : ∀ v : Fin 13, ∀ u : Fin 10, ∀ e : Fin 40,
    test 39 561 (v.val+10) (u.val+1) e.val = true := by decide +kernel

theorem meaning {D S v u e h : ℕ} (hv : 0 < v)
    (hl : lower v e ≤ 3*v*h) (ht : test D S v u e = true) :
    D*(v+u) ≤ S+H u+u*e+h := by
  simp only [test, decide_eq_true_eq] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*v by omega)
  rw [Nat.mul_add (3*v) (S+H u+u*e) h]
  omega

theorem small : ∀ u : Fin 11,
    39*u.val+36*(7-u.val) ≤ 291+H u.val := by decide +kernel

theorem endpoints : floorBlue 28 = 728 ∧
    39*23 ≤ 582+floorBlue 23 ∧
    39*23 < 3*floorBlue 23 ∧
    39*10-H 10 = 270 ∧ 291+270+21 = (582:ℕ) ∧
    78*14-H 14 = 728 ∧ 2*583*10-5 > (11648:ℕ) := by decide

theorem parity {q k : ℕ} (hk : 11655*k ≤ 5824*q) :
    7*q ≤ 11655*(q-2*k) := by omega

theorem halves {t T z : ℕ} (ht : 1000*t ≤ T) (ht' : 1 ≤ t)
    (hz : T ≤ 2*z) : 78 < 2*(z-314*t) := by omega

theorem cycle {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (S P : ι → ℝ) (h : ∀ i, S i ≤ 291 + P i - P (σ i)) :
    ∑ i, S i ≤ Fintype.card ι * (291:ℝ) :=
  Batches161.cycle σ S P 291 h

end Cover161

#print axioms Cover161.lower_ok
#print axioms Cover161.first
#print axioms Cover161.second
#print axioms Cover161.meaning
#print axioms Cover161.small
#print axioms Cover161.endpoints
#print axioms Cover161.parity
#print axioms Cover161.halves
#print axioms Cover161.cycle
