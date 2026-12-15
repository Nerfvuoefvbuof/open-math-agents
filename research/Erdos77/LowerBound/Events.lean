import Obligations
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting a finite cover of exceptional outcomes
-/
open Finset Classical Real
namespace Erdos77Bounds
noncomputable section

variable {V ι α : Type*} [Fintype V] [DecidableEq V] {p : ℝ}

def eventMass (p : ℝ) (A : Draw V → Prop) : ℝ :=
  ∑ y, if A y then drawMass p y else 0

theorem eventMass_bound (hp : 0 < p) (hp1 : p < 1)
    {A : Draw V → Prop} {g : Draw V → ℝ} (hn : ∀ y, 0 ≤ g y)
    (hc : ∀ y, A y → 1 ≤ g y) :
    eventMass p A ≤ ∑ y, drawMass p y * g y := by
  apply sum_le_sum
  intro y _
  have h := (drawMass_pos hp hp1 y).le
  split
  · rename_i hy
    exact le_mul_of_one_le_right h (hc y hy)
  · exact mul_nonneg h (hn y)

theorem event_cover (hp : 0 < p) (hp1 : p < 1)
    (J : Finset α) {A : Draw V → Prop} (B : α → Draw V → Prop)
    (cost : α → ℝ)
    (hc : ∀ y, A y → ∃ a ∈ J, B a y)
    (hb : ∀ a ∈ J, eventMass p (B a) ≤ cost a) :
    eventMass p A ≤ ∑ a ∈ J, cost a := by
  refine le_trans ?_ (sum_le_sum hb)
  unfold eventMass
  rw [sum_comm (s := J)]
  refine sum_le_sum fun y _ => ?_
  have hnn (a : α) (_ : a ∈ J) : 0 ≤ if B a y then drawMass p y else 0 := by
    split
    · exact (drawMass_pos hp hp1 y).le
    · exact le_rfl
  split
  · rename_i hy
    obtain ⟨a,ha,hA⟩ := hc y hy
    apply le_trans _ (single_le_sum hnn ha)
    rw [if_pos hA]
  · exact sum_nonneg hnn

theorem event_split (hp : 0 < p) (hp1 : p < 1)
    {A B C : Draw V → Prop} (hc : ∀ y, A y → B y ∨ C y) :
    eventMass p A ≤ eventMass p B + eventMass p C := by
  unfold eventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have h := (drawMass_pos hp hp1 y).le
  split
  · rename_i hy
    rcases hc y hy with h' | h'
    · rw [if_pos h']
      exact le_add_of_nonneg_right (by split <;> simp [h])
    · rw [if_pos h']
      exact le_add_of_nonneg_left (by split <;> simp [h])
  · apply add_nonneg <;> split <;> simp [h]

def matchBits (P : Finset V) (a : V → Bool) (y : Draw V) : Prop :=
  ∀ x ∈ P, y.2.1 x = true ∨ y.1 x = a x

def manyBits (P : Finset V) (D : ℕ) (y : Draw V) : Prop :=
  D ≤ (P.filter fun x => y.2.1 x = true).card

def bitFactor (t : ℝ) (a u f : Bool) : ℝ :=
  if f then t else if u = a then 1 else 0

theorem bitFactor_sum (p t : ℝ) (a : Bool) :
    (p/2)*(bitFactor t a true true + bitFactor t a false true) +
    ((1-p)/2)*(bitFactor t a true false + bitFactor t a false false) =
    (1+(2*t-1)*p)/2 := by
  cases a <;> simp [bitFactor] <;> ring

omit [Fintype V] [DecidableEq V] in
theorem bitFactor_prod (P : Finset V) (a : V → Bool) (y : Draw V)
    (hy : matchBits P a y) (t : ℝ) :
    (∏ x ∈ P, bitFactor t (a x) (y.1 x) (y.2.1 x)) =
    t ^ (P.filter fun x => y.2.1 x = true).card := by
  rw [← prod_const, prod_filter]
  apply prod_congr rfl
  intro x hx
  unfold bitFactor
  split
  · rfl
  · rename_i hf
    rw [if_pos ((hy x hx).resolve_left hf)]

theorem z_size {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m*m) :
    scaleZ m ^ n ≤ 3 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [scaleZ, ← Real.exp_nat_mul]
  apply le_trans _ Real.exp_one_lt_three.le
  apply exp_le_exp.mpr
  rw [← mul_div_assoc, mul_one, div_le_one (by positivity), pow_two]
  exact_mod_cast hn

theorem q_size {m n l : ℕ} (hm : 1 ≤ m) (hn : n ≤ l*m)
    (hp : p = 10 * log m / m) (hp0 : 0 ≤ p) :
    ((1+p)/2)^n ≤ ((m:ℝ)^10)^l / 2^n := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (1+p)^m ≤ (m:ℝ)^10 := by
    calc
      _ ≤ exp p ^ m := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp p]) _
      _ = _ := by
        rw [← Real.exp_nat_mul, hp, mul_div_cancel₀ _ hm'.ne', ← Real.exp_log (show 0 < (m:ℝ)^10 from by positivity), Real.log_pow]
        norm_num
  rw [Nat.mul_comm] at hn
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1+p) hn).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h _)

theorem heavy_size {m D : ℕ} (hm : 1 ≤ m)
    (hp : p = 10 * log m / m) (hp0 : 0 ≤ p) (hd : 300 * log m ≤ D) :
    ((1+(2*2-1)*p)/2)^m / (2:ℝ)^D ≤ 1/((m:ℝ)^60 * 2^m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : (1+(2*2-1)*p)^m ≤ (m:ℝ)^30 := by
    calc
      _ ≤ exp (3*p) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (3*p)]) _
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_log (show 0 < (m:ℝ)^30 from by positivity), Real.log_pow, hp]
        push_cast
        congr 1
        field_simp
        ring
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have h₁ : (m:ℝ)^90 ≤ (2:ℝ)^D := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    nlinarith [Real.log_nonneg hm1, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) D)]
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₀
    (by positivity : (0:ℝ) ≤ 2^m)) (by positivity))
  field_simp
  simpa only [← pow_add] using h₁

end
end Erdos77Bounds
