/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Compatible pairs and a terminal blue clique
@Nerfvuoefvbuof with Codex
-/
import Erdos161Nested
namespace Pairs161
open Finset Routing161
open scoped Classical
set_option maxHeartbeats 900000

def ready (V : Finset ℕ) (r : ℕ → ℕ → Prop) (j : ℕ) : Prop :=
  ∃ i ∈ V, i < j ∧ ¬r i j

theorem waiting (V : Finset ℕ) (r : ℕ → ℕ → Prop) (t : ℕ)
    (st : ∀ i ∈ V, ∀ j ∈ V, i < j → ready V r i → ¬r i j)
    (hr : ∀ S ⊆ V, (∀ i ∈ S, ∀ j ∈ S, i < j → r i j) → S.card < 26)
    (hb : ∀ S ⊆ V, (∀ i ∈ S, ∀ j ∈ S, i < j → ¬r i j) → S.card < t) :
    (V.filter (fun x => ¬ ready V r x)).card < 26 ∧ V.card ≤ t+24 := by
  have h1 := hr (V.filter (fun x => ¬ ready V r x)) (filter_subset _ _) (by
    intro i hi j hj hij
    by_contra h
    exact (mem_filter.mp hj).2 ⟨i,(mem_filter.mp hi).1,hij,h⟩)
  have h2 := hb (V.filter (ready V r)) (filter_subset _ _) (by
    intro i hi j hj hij
    exact st i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij (mem_filter.mp hi).2)
  have h3 := card_filter_add_card_filter_not (s := V) (ready V r)
  exact ⟨h1,by omega⟩

theorem alternative (V : Finset ℕ) (r : ℕ → ℕ → Prop) (tri : ℕ → ℕ → ℕ → Prop)
    (x y : ℕ) (hx : x ∈ V) (h : ready V r x)
    (stable : ∀ w ∈ V, ∀ z ∈ V, w < z → (tri w z y ↔ r w z)) :
    ∃ w ∈ V, w < x ∧ ¬tri w x y := by
  obtain ⟨w,hw,lt,hn⟩ := h
  exact ⟨w,hw,lt,fun he => hn ((stable w hw x hx lt).mp he)⟩

/-- d more red choices before the early switch, b more pair successes. -/
def slots (t a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => cap 1 t
  | d+1, 0 => cap (d+2) a
  | d+1, b+1 => (t+26) + 2*slots t a d (b+1) + slots t a (d+1) b

def price (t a d b : ℕ) :=
  3^d * (12*(t+26)*Nat.choose (d+b) d + 12*Nat.choose (d+1+a+b) (d+1))

theorem price_base (t a b : ℕ) : cap 1 t ≤ price t a 0 b := by
  have h := cap_bound 1 t
  simp [price] at h ⊢
  omega

theorem price_switch (t a d : ℕ) : cap (d+2) a ≤ price t a (d+1) 0 := by
  have h := cap_bound (d+2) a
  unfold price
  simp only [Nat.add_zero, show d+1+1=d+2 by omega]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < 3^(d+1) by positivity))
  omega

theorem price_step (t a d b : ℕ) :
    (t+26) + 2*price t a d (b+1) + price t a (d+1) b ≤ price t a (d+1) (b+1) := by
  unfold price
  rw [show d+1+(b+1) = (d+1+b)+1 by omega,
      show d+1+1+a+(b+1) = (d+1+1+a+b)+1 by omega,
      Nat.choose_succ_succ (d+1+b) d, Nat.choose_succ_succ (d+1+1+a+b) (d+1)]
  have h1 : 1 ≤ 3^d := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ Nat.choose (d+1+b) d := Nat.choose_pos (by omega)
  have h3 := Nat.mul_le_mul_right (t+26) (Nat.mul_le_mul h1 h2)
  rw [show d+(b+1)=d+1+b by omega, show d+1+a+(b+1) = d+1+1+a+b by omega, pow_succ]
  have h6 : 0 ≤ 3^d * Nat.choose (d+1+1+a+b) (d+1) := Nat.zero_le _
  nlinarith only [h3,h6]

theorem slot_bound (t a d b : ℕ) : slots t a d b ≤ price t a d b := by
  induction d generalizing b with
  | zero => rw [slots]; exact price_base t a b
  | succ d ih =>
    induction b with
    | zero => rw [slots]; exact price_switch t a d
    | succ b hb =>
      rw [slots]
      exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih _)) _) hb).trans
        (price_step t a d b)

variable {α : Type*}

/-- Count exceptional triples by the possible final pairs. -/
theorem rare_total (U : Finset α) (bad : α → α → α → Prop) (k : ℕ)
    (few : ∀ x ∈ U, ∀ y ∈ U, (U.filter fun w => bad w x y).card ≤ k) :
    (∑ w ∈ U, ∑ x ∈ U, (U.filter fun y => bad w x y).card) ≤ U.card*U.card*k := by
  simp only [Finset.card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ U, ∑ _y ∈ U, k := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      apply sum_le_sum
      intro y hy
      simpa only [Finset.card_filter] using few x hx y hy
    _ = _ := by simp [mul_assoc]

theorem rare_filter (U : Finset α) (f : α → ℕ) (d : ℕ) :
    (U.filter fun x => d ≤ f x).card*d ≤ ∑ x ∈ U, f x := by
  let B := U.filter fun x => d ≤ f x
  calc
    _ = ∑ _x ∈ B, d := by simp [B]
    _ ≤ ∑ x ∈ B, f x := sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- Sum the closed-neighborhood costs by swapping their two indices. -/
theorem total_charge (V : Finset α) (N : α → Finset α)
    (sy : ∀ x ∈ V, ∀ y ∈ V, x ∈ N y ↔ y ∈ N x)
    (sub : ∀ x ∈ V, N x ⊆ V)
    (w : α → ℝ) (hw : ∀ x ∈ V, (N x).card * w x ≤ 1) :
    ∑ x ∈ V, ∑ y ∈ N x, w y ≤ (V.card : ℝ) := by
  have eq : ∀ x ∈ V, (∑ y ∈ N x, w y) = ∑ y ∈ V, if y ∈ N x then w y else 0 := by
    intro x hx
    have a : V.filter (fun y => y ∈ N x) = N x := by
      ext y
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub x hx h,h⟩⟩
    rw [← sum_filter,a]
  rw [sum_congr rfl eq,sum_comm]
  calc
    _ = ∑ y ∈ V, (N y).card * w y := by
      apply sum_congr rfl
      intro y hy
      calc
        _ = ∑ x ∈ V, if x ∈ N y then w y else 0 := by
          apply sum_congr rfl
          intro x hx
          simp only [sy x hx y hy]
        _ = _ := by
          rw [← sum_filter]
          have h : V.filter (fun x => x ∈ N y) = N y := by
            ext x
            exact mem_filter.trans ⟨And.right,fun h => ⟨sub y hy h,h⟩⟩
          rw [h,sum_const,nsmul_eq_mul]
    _ ≤ ∑ _y ∈ V, (1:ℝ) := sum_le_sum hw
    _ = _ := by simp

end Pairs161

#print axioms Pairs161.waiting
#print axioms Pairs161.alternative
#print axioms Pairs161.price_base
#print axioms Pairs161.price_switch
#print axioms Pairs161.price_step
#print axioms Pairs161.slot_bound
#print axioms Pairs161.rare_total
#print axioms Pairs161.rare_filter
#print axioms Pairs161.total_charge
