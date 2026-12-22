/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Copying weighted lists and selecting favorable prescriptions
@Nerfvuoefvbuof with Codex

Partial results. See Weighted.md for the application.
-/
import Erdos161Pattern

open Finset
open scoped Classical
namespace Weighted161

/-- In a uniform random copy step the expected negative log mass
    is at most its value before copying. Change of log base just scales
    the two sides by the same positive number. -/
theorem copy_log {Y : Type*} [Fintype Y] {m : ℕ} (hm : 0 < m)
    (f : Fin m → Y → ℝ) (hf : ∀ i y, 0 ≤ f i y)
    (hp : 0 < ∑ y, ∏ i, f i y) :
    (∀ i, 0 < ∑ y, (f i y)^m) ∧
    (∑ i, -Real.log (∑ y, (f i y)^m)) ≤
      (m:ℝ) * (-Real.log (∑ y, ∏ i, f i y)) := by
  have h := Erdos161Holder.finite_holder hm f hf
  have hpos := pow_pos hp m
  have ht : ∀ i, 0 < ∑ y, (f i y)^m := by
    intro i
    have hu : 0 ≤ ∑ y, (f i y)^m := sum_nonneg fun y _ => pow_nonneg (hf i y) _
    by_contra! he
    have zero := le_antisymm he hu
    rw [prod_eq_zero (mem_univ i) zero] at h
    exact hpos.not_ge h
  refine ⟨ht,?_⟩
  have he := Real.log_le_log hpos h
  rw [Real.log_pow, Real.log_prod (fun i _ => (ht i).ne')] at he
  rw [sum_neg_distrib, mul_neg]
  exact neg_le_neg he

/-- If at least one out of B templates is favorable, one such template
    has cost at most B times the expected cost. -/
theorem choose_good {X : Type*} [Fintype X] [Nonempty X]
    (G : Finset X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    {B : ℕ} (hg : Fintype.card X ≤ B*G.card)
    {C : ℝ} (hc : ∑ x, f x ≤ (Fintype.card X : ℝ) * C) :
    ∃ x ∈ G, f x ≤ B * C := by
  have hp : 0 < B*G.card := lt_of_lt_of_le Fintype.card_pos hg
  have hpos : 0 < G.card := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hv : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnon : 0 ≤ (Fintype.card X : ℝ)*C := (sum_nonneg fun x _ => hf x).trans hc
  have hz : 0 ≤ C := nonneg_of_mul_nonneg_right hnon hv
  by_contra! h
  have H : ∑ _x ∈ G, (B:ℝ)*C < ∑ x ∈ G, f x :=
    sum_lt_sum_of_nonempty (card_pos.mp hpos) h
  have le : ∑ x ∈ G, f x ≤ ∑ x, f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun x _ _ => hf x)
  rw [sum_const, nsmul_eq_mul] at H
  have hk : (Fintype.card X : ℝ) ≤ B*(G.card:ℝ) := by exact_mod_cast hg
  linarith only [H,le,hc,mul_le_mul_of_nonneg_right hk hz]

end Weighted161

#print axioms Weighted161.copy_log
#print axioms Weighted161.choose_good
