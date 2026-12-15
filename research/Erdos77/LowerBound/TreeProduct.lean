import TreeNumeric
import Leaf

/-!
# Multiplying the block costs of a fixed labelled tree

The child counts sum to the number of non-root vertices. Removing child
labels therefore leaves one more variable than (m-1) times the number of
nodes. The factor of two from this extra variable pays for the two choices
of root colour.
-/

namespace Erdos77Bounds

open Finset Real Classical
noncomputable section

variable {V : Type*} {m H h s : ℕ} {p r : ℝ}

/-- One prescribed colour per variable in the block, together with
the minimum-weight cost or terminal root penalty as appropriate. -/
def nodeBound (p : ℝ) (B : Finset V) (a : ℝ) (isRoot terminal : Prop) : ℝ :=
  (if isRoot then (if terminal then (1-p)^B.card else 1)
    else g a / B.card) / 2^B.card

private lemma tree_denominator (B : Fin (s+1) → Finset V) (c : Fin (s+1) → ℕ)
    (hsum : ∑ x, c x = s) (hB : ∀ x, (B x).card + c x = m) (hm : 1 ≤ m) :
    (∏ x, (2:ℝ)^(B x).card) = 2 * ((2:ℝ)^(m-1))^(s+1) := by
  have ht : ∑ x, ((B x).card + c x) = ∑ _ : Fin (s+1), m :=
    sum_congr rfl (fun x _ => hB x)
  rw [sum_add_distrib, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
  have hmul : (s+1)*m = (m-1)*(s+1)+(s+1) := by
    rw [← Nat.succ_mul, show (m-1).succ = m by omega, Nat.mul_comm]
  rw [hmul] at ht
  have htotal : ∑ x, (B x).card = 1 + (m-1)*(s+1) := by omega
  rw [prod_pow_eq_pow_sum, htotal, pow_add, pow_one, pow_mul]

private lemma tree_numerator (root : Fin (s+1)) (L : Finset (Fin (s+1)))
    (B : Fin (s+1) → Finset V) (a : Fin (s+1) → ℝ) (c : Fin (s+1) → ℕ)
    (hroot : root ∉ L) (ha : ∀ x ∉ L, a x = 0)
    (hB : ∀ x, (B x).card + c x = m) :
    (∏ x, if x = root then (if s+1 < h then (1-p)^(B x).card else 1)
      else g (a x) / (B x).card) =
      (if s+1 < h then (1-p)^(m-c root) else 1) *
      ((∏ x ∈ univ.erase root, (1:ℝ) / ((m-c x : ℕ) : ℝ)) * ∏ x ∈ L, g (a x)) := by
  have hcard (x) : (B x).card = m-c x := by have := hB x; omega
  have hsub : L ⊆ univ.erase root :=
    fun x hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hroot, mem_univ _⟩
  have hg : (∏ x ∈ L, g (a x)) = ∏ x ∈ univ.erase root, g (a x) :=
    prod_subset hsub (fun x _ hx => by rw [ha x hx, g_zero])
  rw [← mul_prod_erase _ _ (mem_univ root), if_pos rfl, hcard root, hg,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro x hx
  rw [if_neg (mem_erase.mp hx).1, hcard x]
  ring

/-- Multiply the fixed-block estimates. All leaf penalties are retained. -/
theorem tree_bound_product (root : Fin (s+1)) (L : Finset (Fin (s+1)))
    (B : Fin (s+1) → Finset V) (a : Fin (s+1) → ℝ) (c : Fin (s+1) → ℕ)
    (hroot : root ∉ L) (ha : ∀ x ∉ L, a x = 0)
    (hc : ∀ x, c x ≤ H) (hsum : ∑ x, c x = s)
    (hB : ∀ x, (B x).card + c x = m)
    (hs : s+1 ≤ H) (hm : 10*H^2 ≤ m)
    (heq : p = 10 * Real.log (m:ℝ) / m) (hp : p ≤ 1)
    (hr : rootFactor m r (s+1) = if s+1 < h then (1:ℝ)/(m:ℝ)^5 else 1) :
    (∏ x, nodeBound p (B x) (a x) (x = root) (s+1 < h)) ≤
      rootFactor m r (s+1) * Real.exp (2*(H:ℝ)/m) /
        (2 * ((2:ℝ)^(m-1))^(s+1) * (m:ℝ)^s) * ∏ x ∈ L, g (a x) := by
  have hH : 1 ≤ H := by omega
  have hm1 : 1 ≤ m := by nlinarith
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw := tree_weight_product (by omega : 1 ≤ s+1) hs hm root c hc hsum
  rw [Nat.add_sub_cancel] at hw
  have ht : (if s+1 < h then (1-p)^(m-c root) else 1) ≤ rootFactor m r (s+1) := by
    rw [hr]
    split
    · exact tree_root_penalty hH hm (hc root) heq hp
    · exact le_rfl
  have hg : 0 ≤ ∏ x ∈ L, g (a x) := prod_nonneg (fun _ _ => g_nonneg _)
  have hw' := mul_le_mul_of_nonneg_right hw hg
  have hnum := mul_le_mul ht hw'
    (mul_nonneg (prod_nonneg (fun _ _ => by positivity)) hg) (rootFactor_nonneg _ _ hm' _)
  have hexpand (x : Fin (s+1)) :
      nodeBound p (B x) (a x) (x = root) (s+1 < h) =
        (if x = root then (if s+1 < h then (1-p)^(B x).card else 1)
          else g (a x) / (B x).card) / 2^(B x).card := by
    by_cases hx : x = root <;> by_cases ht' : s+1 < h <;>
      simp only [nodeBound, hx, ht', if_true, if_false]
  simp_rw [hexpand]
  rw [prod_div_distrib, tree_denominator B c hsum hB hm1,
    tree_numerator root L B a c hroot ha hB]
  apply (div_le_div_of_nonneg_right hnum (by positivity)).trans
  exact le_of_eq (by ring)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.tree_bound_product
