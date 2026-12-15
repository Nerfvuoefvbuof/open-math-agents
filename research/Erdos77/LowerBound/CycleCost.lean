import RareCases
import CycleBudget

/-!
# Total cost of dangerous cycles through one variable

Charge the union of each fixed cycle using the cluster bound. The
number of candidate cycles carries a codegree factor, giving a small
ratio δ after the powers of the ordinary degree have been absorbed.
-/

namespace Erdos77Bounds

open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

theorem cycle_cost (I : Finset ι) (E : ι → Finset V) (v : V)
    {m D H d c : ℕ} {δ p Q : ℝ} {L : Draw V → Prop}
    (hp : 0 < p) (hp1 : p < 1) (B : BitBounds L p Q m D)
    (hm : 2 ≤ m) (heq : p = 10 * Real.log m / m) (hH : H ≤ m)
    (he : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d)
    (hc : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ c)
    (hd' : (d : ℝ)/2^m ≤ 1) (hc' : (c:ℝ) ≤ d*δ) (hδ : 0 ≤ δ) :
    eventMass p (fun y => L y ∧ cycleAt I E m H v y) ≤
      (m : ℝ) * (3 * δ * (4 * (m:ℝ)^11)^H) * Q := by
  have hQ := B.pos
  let A (s : ℕ) (y : Draw V) := L y ∧
    ∃ J ∈ cycleFamily I E v m s, ∀ i ∈ J, threatened E i y
  let charge (s : ℕ) := 3 * δ * (4 * (m:ℝ)^11)^s * Q
  have hfixed (s : ℕ) (hs : s ∈ Icc 3 H) : eventMass p (A s) ≤ charge s := by
    obtain ⟨hs₀, hs₁⟩ := mem_Icc.mp hs
    apply le_trans (event_cover hp hp1 (cycleFamily I E v m s)
      (fun J y => L y ∧ ∀ i ∈ J, threatened E i y)
      (fun _ => 3 * Q * (4 * (m:ℝ)^10 / 2^m)^s) ?_ ?_)
    · rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (cycleFamily_card_nat he hd hc v s)) (by positivity)).trans
          (cycle_numeric hm hs₀ hd' hc' hδ hQ)
    · rintro y ⟨hy, J, hJ, hh⟩
      exact ⟨J, hJ, hy, hh⟩
    · intro J hJ
      obtain ⟨_, hcard, _, hsup⟩ := cycleFamily_spec hJ
      exact B.cluster hp hp1 hm heq E J hcard (hs₁.trans hH) hsup
  have hbase : 1 ≤ 4 * (m:ℝ)^11 :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega)))
  have hsum (s : ℕ) (hs : s ∈ Icc 3 H) : eventMass p (A s) ≤ charge H := by
    apply (hfixed s hs).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hbase (mem_Icc.mp hs).2) (by positivity)) hQ
  apply le_trans (event_cover hp hp1 (Icc 3 H) A (fun _ => charge H) ?_ hsum)
  · have hn : (Icc 3 H).card ≤ m := by rw [Nat.card_Icc]; omega
    rw [sum_const, nsmul_eq_mul, mul_assoc (m:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by unfold charge; positivity)
  · rintro y ⟨hy, s, hs, hh⟩
    exact ⟨s, hs, hy, hh⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.cycle_cost
