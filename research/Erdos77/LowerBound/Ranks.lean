import Experiment
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Changing from distinct grid samples to uniform ranks

Conditional on no ties, a uniform finite grid sample is a uniform
injection. Its induced ordering has exactly the law used by Experiment.
The unnormalized identity also holds when no injection exists.
-/

namespace Erdos77Bounds
open Finset Equiv
noncomputable section

variable {V : Type*} [Fintype V] {M : ℕ}

private def scores (f : V ↪ Fin M) := univ.image f

private theorem scores_card (f : V ↪ Fin M) : (scores f).card = Fintype.card V :=
  (card_image_of_injective _ f.injective).trans card_univ

private def ontoScores (f : V ↪ Fin M) : V ≃ scores f :=
  Equiv.ofBijective (fun v => ⟨f v, mem_image.mpr ⟨v, mem_univ _, rfl⟩⟩) (by
    constructor
    · intro x y h
      exact f.injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      obtain ⟨x,_,hx⟩ := mem_image.mp hi
      exact ⟨x, Subtype.ext hx⟩)

def gridRanks (f : V ↪ Fin M) : Perm V :=
  ((ontoScores f).trans ((scores f).orderIsoOfFin (scores_card f)).symm.toEquiv).trans
    (Fintype.equivFin V).symm

theorem gridRanks_le (f : V ↪ Fin M) (x y : V) :
    Fintype.equivFin V (gridRanks f x) ≤ Fintype.equivFin V (gridRanks f y) ↔ f x ≤ f y := by
  simp only [gridRanks, trans_apply, apply_symm_apply, OrderIso.coe_toEquiv,
    OrderIso.le_iff_le]
  rfl

theorem gridRanks_comp (f : V ↪ Fin M) (σ : Perm V) :
    gridRanks (σ.toEmbedding.trans f) = σ.trans (gridRanks f) := by
  have he : scores (σ.toEmbedding.trans f) = scores f := by
    ext x
    simp only [scores, mem_image, mem_univ, true_and, Function.Embedding.trans_apply,
      coe_toEmbedding]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨σ a,ha⟩
    · rintro ⟨a,ha⟩
      obtain ⟨z,rfl⟩ := σ.surjective a
      exact ⟨z,ha⟩
  apply Equiv.ext
  intro x
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  simp only [gridRanks, trans_apply, apply_symm_apply, OrderIso.coe_toEquiv,
    orderIsoOfFin_symm_apply]
  change (scores (σ.toEmbedding.trans f)).sort.idxOf (f (σ x)) =
    (scores f).sort.idxOf (f (σ x))
  rw [he]

variable [DecidableEq V]

private def reOrder (σ : Perm V) : (V ↪ Fin M) ≃ (V ↪ Fin M) where
  toFun f := σ.toEmbedding.trans f
  invFun f := σ.symm.toEmbedding.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem gridRanks_uniform (M : ℕ) (W : Perm V → ℝ) :
    (Fintype.card (Perm V) : ℝ) * (∑ f : V ↪ Fin M, W (gridRanks f)) =
    (Fintype.card (V ↪ Fin M) : ℝ) * (∑ π, W π) := by
  classical
  calc
    _ = ∑ _σ : Perm V, ∑ f : V ↪ Fin M, W (gridRanks f) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ σ : Perm V, ∑ f : V ↪ Fin M, W (σ.trans (gridRanks f)) := by
      refine sum_congr rfl fun σ _ => ?_
      have h := (reOrder (M := M) σ).sum_comp (fun f => W (gridRanks f))
      simpa only [reOrder, Equiv.coe_fn_mk, gridRanks_comp] using h.symm
    _ = _ := by
      rw [sum_comm]
      have he (f : V ↪ Fin M) : (∑ σ : Perm V, W (σ.trans (gridRanks f))) = ∑ π, W π :=
        Equiv.sum_comp (Equiv.mulLeft (gridRanks f)) W
      simp only [he, sum_const, card_univ, nsmul_eq_mul]

/-- The mass of grid samples discarded because of ties is at most n²/M.
Together with gridRanks_uniform this bounds the absolute error incurred
by working on distinct grid samples. -/
theorem grid_tie_bound (V : Type*) [Fintype V] [DecidableEq V]
    (M : ℕ) (hm : 0 < M) (hn : Fintype.card V ≤ M) :
    1 - (Fintype.card (V ↪ Fin M) : ℝ) / Fintype.card (V → Fin M) ≤
      (Fintype.card V : ℝ)^2 / M := by
  rw [Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  let n := Fintype.card V
  have hp : (0 : ℝ) < M := by exact_mod_cast hm
  have hs : (n : ℝ) ≤ M := by exact_mod_cast hn
  have hv : (M - n)^n ≤ M.descFactorial n :=
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ M) n) n).trans
      (Nat.pow_sub_le_descFactorial M n)
  have he : ((M:ℝ) - n)^n ≤ (M.descFactorial n : ℝ) := by
    have hc : ((M-n : ℕ) : ℝ)^n ≤ (M.descFactorial n : ℝ) := by exact_mod_cast hv
    rwa [Nat.cast_sub (show n ≤ M from hn)] at hc
  have hneg : -(2:ℝ) ≤ -((n:ℝ)/M) := by linarith [(div_le_one hp).mpr hs]
  have hd : 1 - (n : ℝ)^2/M ≤ (M.descFactorial n : ℝ) / (M:ℝ)^n := by
    calc
      _ = 1 + (n:ℝ) * (-((n:ℝ) / M)) := by ring
      _ ≤ (1 + -((n:ℝ)/M))^n := one_add_mul_le_pow hneg _
      _ = ((M:ℝ) - n)^n / (M:ℝ)^n := by
        rw [← div_pow, sub_div, div_self hp.ne', sub_eq_add_neg]
      _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)
  exact sub_le_comm.mp hd

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridRanks_uniform
#print axioms Erdos77Bounds.grid_tie_bound
