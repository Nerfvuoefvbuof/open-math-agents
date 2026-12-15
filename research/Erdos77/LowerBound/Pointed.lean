import TreeCost
import Experiment

/-!
# Accounting for labellings of a pointed witness

Fix an edge to delete. A witness of size s has a root, a node through that
edge, and s-1 parent choices. Every way to label it is charged, even when
several labellings induce the same parent map. This is important for trees
with many interchangeable leaves.
-/

open Finset
namespace Erdos77Bounds
noncomputable section

abbrev Pointing (s : ℕ) := Fin s × Fin s × (Fin (s-1) → Fin s)

def perPoint (m b ρ : ℝ) (s : ℕ) (f : Pointing s) : ℝ :=
  8 * rootFactor m (mapRate b ρ) s * b^s * ρ ^ leafCount f.2.2

theorem sum_perPoint (m b ρ : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    (∑ f : Pointing s, perPoint m b ρ s f) / (s.factorial : ℝ) = treeCost m b ρ s := by
  have he : s.factorial = s * (s-1).factorial := by
    cases s with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [he, Nat.cast_mul]
  unfold perPoint treeCost
  simp only [Pointing, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  field_simp

variable {Ω : Type*} [Fintype Ω] {s : ℕ}

/-- Total mass charged to a specific code, counting every labelling. -/
def labelledMass (loss : Ω → ℝ)
    (code : Ω → Equiv.Perm (Fin s) → Pointing s) (f : Pointing s) : ℝ := by
  classical
  exact ∑ e : Equiv.Perm (Fin s), ∑ w with code w e = f, loss w

theorem labelledMass_sum (loss : Ω → ℝ) (code : Ω → Equiv.Perm (Fin s) → Pointing s) :
    ∑ f, labelledMass loss code f = (s.factorial : ℝ) * ∑ w, loss w := by
  classical
  unfold labelledMass
  rw [sum_comm]
  simp only [sum_fiberwise, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

theorem labelledMass_bound (loss : Ω → ℝ) (code : Ω → Equiv.Perm (Fin s) → Pointing s)
    {m b ρ Q : ℝ} (hs : 1 ≤ s)
    (h : ∀ f, labelledMass loss code f ≤ perPoint m b ρ s f * Q) :
    ∑ w, loss w ≤ treeCost m b ρ s * Q := by
  have hp : (0:ℝ) < s.factorial := by positivity
  have hh := sum_le_sum (s := univ) (fun f _ => h f)
  rw [labelledMass_sum, ← sum_mul] at hh
  rw [← sum_perPoint m b ρ s hs, div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  exact hh

/-- Auxiliary randomness (for example uniform priorities) may be included
in Ω. The losses can count a given outcome at more than one size. -/
structure PointedCover (Ω : Type*) [Fintype Ω] (m b ρ Q Δ : ℝ) (H : ℕ) where
  exception : ℝ
  loss : ℕ → Ω → ℝ
  code : ∀ i : ℕ, Ω → Equiv.Perm (Fin (i+1)) → Pointing (i+1)
  cover : Δ ≤ exception + ∑ i ∈ range H, ∑ w, loss (i+1) w
  rare : exception ≤ 1/m^4 * Q
  bound : ∀ i ∈ range H, ∀ f,
    labelledMass (loss (i+1)) (code i) f ≤ perPoint m b ρ (i+1) f * Q

theorem PointedCover.estimate {m b ρ Q Δ : ℝ} {H : ℕ}
    (A : PointedCover Ω m b ρ Q Δ H) :
    Δ ≤ (1/m^4 + ∑ i ∈ range H, treeCost m b ρ (i+1)) * Q := by
  rw [add_mul, sum_mul]
  apply A.cover.trans
  apply add_le_add A.rare
  apply sum_le_sum
  intro i hi
  exact labelledMass_bound _ _ (by omega : 1 ≤ i+1)
    (A.bound _ hi)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.PointedCover.estimate
