/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Dispersed red completions
@Nerfvuoefvbuof with Codex
-/
import Erdos161Loads

namespace Diffuse161
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

/-- A choice has forward constraints for each pair and reverse constraints
    for each of its two endpoints. The Ramsey hypothesis is on the pairs. -/
theorem two_way {I J E X : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (u v w : I → E → Finset I) (used : I → X → E → Prop)
    (off : ∀ i e, i ∉ u i e ∧ i ∉ v i e ∧ i ∉ w i e)
    (r : ℕ) (labels : 3*r < Fintype.card J)
    (small : ∀ i e, (u i e).card ≤ r ∧ (v i e).card ≤ r ∧ (w i e).card ≤ r)
    (mono : ∀ i (f : E → J), ∃ x c, ∀ e, used i x e → f e = c) :
    ∃ A : Finset I, Fintype.card I ≤ A.card * (Fintype.card J)^2 ∧
      ∀ i ∈ A, ∃ x, ∀ e, used i x e → ∀ j ∈ A,
        j ∉ u i e ∧ j ∉ v i e ∧ j ∉ w i e := by
  let targets := fun i e => (u i e ∪ v i e) ∪ w i e
  have ho : ∀ i e, i ∉ targets i e := by
    intro i e
    obtain ⟨a,b,c⟩ := off i e
    simp [targets,a,b,c]
  have hs : ∀ i e, (targets i e).card < Fintype.card J := by
    intro i e
    obtain ⟨a,b,c⟩ := small i e
    have h := card_union_le (u i e) (v i e)
    have g := card_union_le (u i e ∪ v i e) (w i e)
    unfold targets
    omega
  obtain ⟨A,h,hh⟩ := Loads161.select_packets targets used ho hs mono
  refine ⟨A,h,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := hh i hi
  refine ⟨x,?_⟩
  intro e he j hj
  simpa [targets,and_assoc] using hx e he j hj

/-- Second moment of the masses after a group draw, before normalization. -/
theorem inflation {I : Type*} (S : Finset I) (μ w q : I → ℝ) {C B : ℝ}
    (hc : 0 ≤ C)
    (hw : ∀ i ∈ S, (w i)^2 ≤ (μ i)^2 * (1+C*q i))
    (bound : ∑ i ∈ S, (μ i)^2*q i ≤ B) :
    ∑ i ∈ S, (w i)^2 ≤ (∑ i ∈ S, (μ i)^2) + C*B := by
  calc
    _ ≤ ∑ i ∈ S, ((μ i)^2 + C*((μ i)^2*q i)) := by
      exact sum_le_sum fun i hi => by linarith only [hw i hi]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound hc)

/-- A common center with small squared error gives a small cell diameter. -/
theorem diameter {I : Type*} (S : Finset I) (μ a b c : I → ℝ) (E : ℝ)
    (pos : ∀ i ∈ S, 0 ≤ μ i)
    (h : ∑ i ∈ S, μ i * (a i - c i)^2 ≤ E)
    (g : ∑ i ∈ S, μ i * (b i - c i)^2 ≤ E) :
    ∑ i ∈ S, μ i * (a i - b i)^2 ≤ 4*E := by
  have x : ∑ i ∈ S, μ i * (a i - b i)^2 ≤
      ∑ i ∈ S, (2*(μ i * (a i - c i)^2)+2*(μ i * (b i - c i)^2)) := by
    apply sum_le_sum
    intro i hi
    nlinarith only [mul_nonneg (pos i hi) (sq_nonneg (a i+b i-2*c i))]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at x
  linarith

theorem cell_size {I : Type*} (S : Finset I) (μ : I → ℝ) {Z a : ℝ}
    (ha : 0 ≤ a) (hm : a ≤ ∑ i ∈ S, μ i) (hz : ∑ i ∈ S, (μ i)^2 ≤ Z) :
    a^2 ≤ (S.card : ℝ)*Z := by
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) μ
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  exact le_trans (by nlinarith : a^2 ≤ (∑ i ∈ S, μ i)^2)
    (cs.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)))

/-- The factor introduced by a shared set of c possible activations. -/
theorem covariance {q s : ℝ} (c : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : 1/4 ≤ (1-q)^c) :
    s^2 / (1-q)^c - s^2 ≤ 4*s^2*q*c := by
  have hb : 1 - q*c ≤ (1-q)^c := by
    clear hs
    induction c with
    | zero => simp
    | succ c ih =>
      have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq')
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [h,mul_nonneg (sq_nonneg q) (Nat.cast_nonneg (α := ℝ) c)]
  have hh : 1 ≤ (1+4*q*c)*(1-q)^c := by
    nlinarith only [hb, mul_le_mul_of_nonneg_left hs
      (mul_nonneg hq (Nat.cast_nonneg (α := ℝ) c))]
  have hp : 0 < (1-q)^c := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg s)]

/-- Contribution of common neighbors to the variance in one class. -/
theorem local_paths {I : Type*} (S : Finset I) (d : I → ℝ) {D : ℝ}
    (h : ∀ x ∈ S, 0 ≤ d x ∧ d x ≤ D) :
    ∑ x ∈ S, (d x)^2 ≤ D * ∑ x ∈ S, d x := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by nlinarith [(h i hi).1, (h i hi).2]

theorem edge_potential {n s e f g M R q triangles : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hm : 0 < M)
    (prune : f + M*n*R ≤ e)
    (rate : q = 1/(M*n))
    (next : g ≤ s^2 * (f + 12*q*triangles)) :
    g/(s*n)^2 ≤ e/n^2 - M*R/n + 12*triangles/(M*n^3) := by
  apply le_trans (div_le_div_of_nonneg_right next (sq_nonneg _))
  rw [rate]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left prune (mul_nonneg hm.le hn.le)]

theorem deficit {a b r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (bound : a-r-d ≤ b ∨ 1 ≤ b) :
    max (1-b) 0 ≤ max (1-a) 0 + r + d := by
  have x := le_max_left (1-a) 0
  have y := le_max_right (1-a) 0
  apply max_le
  · rcases bound with h|h <;> linarith
  · linarith

/-- Combined loss estimate in the repeated random selection. -/
theorem loss {m M D ε pruned deviations dropped active : ℝ}
    (hm : 0 ≤ m) (hM : 0 < M) (he : 0 < ε)
    (bound : 100*(D+1) ≤ M*ε)
    (hp : M*pruned ≤ (D+1)*m)
    (hd : 20*deviations ≤ ε*m)
    (ha : dropped ≤ 2*(pruned+deviations))
    (hb : 4*active ≤ ε*m) : dropped+active ≤ ε*m := by
  have h : 100*pruned ≤ ε*m := by
    apply le_of_mul_le_mul_left _ hM
    nlinarith only [hp,mul_le_mul_of_nonneg_right bound hm]
  nlinarith only [h,hd,ha,hb,mul_nonneg he.le hm]

/-- The grid example, with labels numbered from zero through q.
    Each row keeps one maximum, and all other used labels are distinct. -/
theorem grid {I : Type*} (D : Finset I) (S : I → Finset ℕ) (q : ℕ)
    (cap : ∀ i ∈ D, ∀ x ∈ S i, x ≤ q)
    (blue : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S i, x < y → x ∉ S j) :
    (∑ i ∈ D, (S i).card) ≤ D.card + q := by
  let U := fun i => (S i).filter fun x => ∃ y ∈ S i, x < y
  have single : ∀ i, (S i).card ≤ 1+(U i).card := by
    intro i
    let p := fun x => ∃ y ∈ S i, x < y
    have low : ((S i).filter fun x => ¬p x).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
      obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
      exact le_antisymm (le_of_not_gt fun e => hy₂ ⟨x,hx₁,e⟩)
        (le_of_not_gt fun e => hx₂ ⟨y,hy₁,e⟩)
    have z := card_filter_add_card_filter_not (s := S i) p
    change (S i).card ≤ 1+((S i).filter p).card
    omega
  have dj : (D : Set I).PairwiseDisjoint U := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,y,b,c⟩ := mem_filter.mp hx
    exact blue i hi j hj ne x a y b c (mem_filter.mp hx').1
  have sub : D.biUnion U ⊆ range q := by
    intro x hx
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hx
    obtain ⟨_,y,b,c⟩ := mem_filter.mp hu
    exact mem_range.mpr (lt_of_lt_of_le c (cap i hi y b))
  have bound := card_le_card sub
  rw [card_biUnion dj,card_range] at bound
  have hs := sum_le_sum (s := D) (fun i _ => single i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  exact hs.trans (Nat.add_le_add_left bound _)

/-- Bound a two-step sum in terms of overlap at the second step. -/
theorem path_cost {I : Type*} (S : Finset I) (d : I → ℝ) {H C η : ℝ}
    (hh : 0 ≤ H) (hc : 0 ≤ C)
    (mass : (S.card : ℝ) ≤ C*H)
    (sparse : ∑ i ∈ S, (d i)^2 ≤ η*H) :
    (∑ i ∈ S, d i)^2 ≤ C * η * H^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  apply le_trans cs
  have h := mul_le_mul mass sparse (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hc hh)
  linarith only [h]

end Diffuse161

#print axioms Diffuse161.two_way
#print axioms Diffuse161.inflation
#print axioms Diffuse161.diameter
#print axioms Diffuse161.cell_size
#print axioms Diffuse161.covariance
#print axioms Diffuse161.local_paths
#print axioms Diffuse161.edge_potential
#print axioms Diffuse161.deficit
#print axioms Diffuse161.loss
#print axioms Diffuse161.grid
#print axioms Diffuse161.path_cost
