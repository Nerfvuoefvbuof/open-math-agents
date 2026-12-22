/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | A one-destination certificate
@Nerfvuoefvbuof with Codex

The literal table can be computed by check_one_target.py. Only the lower
bounds are needed. Lean checks every induction step and both strict margins.
-/
import Erdos161Tags

namespace OneTarget161

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def C (v : ℕ) := v * (v-1) / 2
def H (v : ℕ) := v * (v-1) * (v-2) / 6
def F (u v : ℕ) : ℕ :=
  let row : List ℕ := match u with
    | 0 => [0, 0, 0, 0, 0, 1, 3, 6, 10, 16, 24, 34, 46, 60, 78, 98, 123, 151, 181, 216, 255, 298, 347, 402, 462, 525, 594, 669, 751]
    | 1 => [0, 0, 0, 1, 3, 6, 11, 18, 27, 38, 52, 69, 89, 112, 138, 169, 203, 243, 287, 334, 387, 445, 508, 578, 655, 738, 825, 919, 1020]
    | 2 => [0, 0, 0, 1, 4, 9, 16, 26, 39, 55, 74, 97, 124, 155, 190, 229, 274, 323, 379, 440, 505, 577, 655, 739, 831, 931, 1038, 1150, 1270]
    | 3 => [0, 0, 0, 1, 4, 10, 19, 31, 47, 67, 91, 119, 152, 190, 233, 281, 334, 394, 459, 532, 611, 695, 787, 886, 992, 1107, 1231, 1363, 1501]
    | 4 => [0, 0, 0, 1, 4, 10, 20, 34, 52, 75, 103, 136, 174, 218, 268, 324, 386, 454, 530, 612, 703, 801, 905, 1018, 1139, 1268, 1407, 1556, 1714]
    | 5 => [0, 0, 0, 1, 4, 10, 20, 35, 55, 80, 111, 148, 191, 240, 296, 359, 429, 506, 590, 683, 783, 893, 1011, 1136, 1271, 1415, 1568, 1732, 1907]
    | 6 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 83, 116, 156, 203, 257, 318, 387, 464, 549, 642, 743, 854, 973, 1103, 1242, 1389, 1547, 1715, 1893, 2083]
    | 7 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 119, 161, 211, 269, 335, 409, 492, 584, 685, 795, 914, 1044, 1183, 1334, 1495, 1665, 1847, 2040, 2244]
    | 8 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 164, 216, 277, 347, 426, 514, 612, 720, 838, 966, 1104, 1254, 1414, 1587, 1771, 1965, 2172, 2391]
    | 9 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165, 219, 282, 355, 438, 531, 634, 748, 873, 1009, 1156, 1314, 1485, 1667, 1863, 2071, 2290, 2523]
    | 10 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 285, 360, 446, 543, 651, 770, 901, 1044, 1199, 1366, 1545, 1738, 1943, 2163, 2396, 2641]
    | 11 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 286, 363, 451, 551, 663, 787, 923, 1072, 1234, 1409, 1597, 1798, 2014, 2243, 2488, 2747]
    | 12 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 286, 364, 454, 556, 671, 799, 940, 1094, 1262, 1444, 1640, 1850, 2074, 2314, 2568, 2839]
    | 13 => [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 286, 364, 455, 559, 676, 807, 952, 1111, 1284, 1472, 1675, 1893, 2126, 2374, 2639, 2919]
    | _ => []
  row.getD v 0

theorem base : ∀ u : Fin 14, F u.val 0 = 0 := by decide +kernel

/-- Every term in the minimum is above the specified bound. -/
theorem recursion : ∀ (u : Fin 14) (v r : Fin 29),
    (0 < r.val ∧ r.val ≤ v.val) →
    F u.val v.val ≤ 3 * H r.val / 10 + u.val * C r.val +
        r.val * C (v.val-r.val) + F u.val (v.val-r.val) := by decide +kernel

theorem cutoffs : 3 * F 0 28 > 78 * 28 ∧
    3 * F 0 21 > 39 * 21 := by decide +kernel

def charge (D B U u v : ℕ) : Bool :=
  decide ((v ≤ B ∧ B-1 ≤ u) ∨
    D*v + D*min u B + H (min v B) <
       U + D*min v B + H (min u B) + F u v)

theorem first : ∀ (u : Fin 14) (v : Fin 27),
    charge 78 14 728 u.val (v.val+1) = true := by decide +kernel

theorem second : ∀ (u : Fin 11) (v : Fin 20),
    charge 39 10 270 u.val (v.val+1) = true := by decide +kernel

/-- Extra score for replacing two ordinary ten-slot groups by a clique
    and a vacancy, in units of s. Allow s bits per clique. -/
theorem replacements :
    2*(39*16-2*270)-1 = (167:ℕ) ∧
    2*(39*15-2*270)-1 = (89:ℕ) ∧
    78*19-2*728-1 = (25:ℕ) := by decide

theorem sources {q k m e : ℝ} (hm : m ≤ 3*k)
    (h : 167*k ≤ 212*q/5 + e) : 835*m ≤ 636*q+15*e := by linarith

end OneTarget161

#print axioms OneTarget161.base
#print axioms OneTarget161.recursion
#print axioms OneTarget161.cutoffs
#print axioms OneTarget161.first
#print axioms OneTarget161.second
#print axioms OneTarget161.replacements
#print axioms OneTarget161.sources
