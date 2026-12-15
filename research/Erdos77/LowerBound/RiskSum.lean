import Events
import GridProduct

/-!
# Charging a union of events and bounding the cost of planting

The measure is any nonnegative mass dominated by the conditional
distribution times a common density bound.
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {Ω α : Type*} [Fintype Ω] {μ : Ω → ℝ}

def riskMass (μ : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ y, if A y then μ y else 0

theorem risk_union (hn : ∀ y, 0 ≤ μ y) {A : Ω → Prop}
    (J : Finset α) (B : α → Ω → Prop) (d : α → ℝ)
    (hc : ∀ y, A y → ∃ i ∈ J, B i y)
    (hd : ∀ i ∈ J, riskMass μ (B i) ≤ d i) :
    riskMass μ A ≤ ∑ i ∈ J, d i := by
  apply le_trans _ (sum_le_sum hd)
  unfold riskMass
  rw [sum_comm (s := J)]
  apply sum_le_sum
  intro y _
  have hh (i) (_ : i ∈ J) : 0 ≤ if B i y then μ y else 0 := by
    split
    · exact hn y
    · exact le_rfl
  split
  · rename_i h
    obtain ⟨i,hi,hb⟩ := hc y h
    exact le_trans (le_of_eq (if_pos hb).symm) (single_le_sum hh hi)
  · exact sum_nonneg hh

theorem risk_cases (hn : ∀ y, 0 ≤ μ y) {A B C : Ω → Prop} (h : ∀ y, A y → B y ∨ C y) :
    riskMass μ A ≤ riskMass μ B + riskMass μ C := by
  unfold riskMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have := hn y
  specialize h y
  split_ifs <;> first | linarith | tauto

theorem risk_restrict (hn : ∀ y, 0 ≤ μ y) {A B : Ω → Prop}
    (h : ∀ y, A y → B y) : riskMass μ A ≤ riskMass μ B := by
  apply sum_le_sum
  intro y _
  have := hn y
  specialize h y
  split_ifs <;> first | linarith | tauto

theorem dual_z {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m*m) :
    exp (2/(m:ℝ)^2) ^ n ≤ 9 := by
  have he : exp (2/(m:ℝ)^2) = (scaleZ m)^2 := by
    unfold scaleZ
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  rw [he, ← pow_mul, Nat.mul_comm, pow_mul]
  apply le_trans (pow_le_pow_left₀ (by unfold scaleZ; positivity) (z_size hm hn) 2)
  norm_num

theorem risk_price {m l H t n : ℕ} {p : ℝ}
    (hm : 2 ≤ m) (hl : l ≤ 2) (hn : n ≤ l*m) (ht : l*m ≤ n+t)
    (hp : p = 10 * log m / m) (hp0 : 0 ≤ p) :
    exp (H:ℝ) * exp (2/(m:ℝ)^2) ^ n * 2 ^ l * ((1+p)/2)^n ≤
      exp (H:ℝ) * 9 * (2*(m:ℝ)^10)^l * (2^t / 2^(l*m)) := by
  have hq := q_size (by omega : 1 ≤ m) hn hp hp0
  have hz := dual_z (by omega : 1 ≤ m) (hn.trans (Nat.mul_le_mul_right m (hl.trans hm)))
  have ht' : 1 / (2:ℝ)^n ≤ 2^t / 2^(l*m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add,Nat.add_comm t]
    exact pow_le_pow_right₀ (by norm_num) ht
  calc
    _ ≤ exp (H:ℝ) * 9 * 2 ^ l * (((m:ℝ)^10)^l / 2^n) := by gcongr
    _ = exp (H:ℝ) * 9 * (2*(m:ℝ)^10)^l * (1/2^n) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)

end
end Erdos77Bounds
#print axioms Erdos77Bounds.risk_price
