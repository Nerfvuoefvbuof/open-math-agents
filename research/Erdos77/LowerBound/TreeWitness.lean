import GridStrict
import GridNodes

/-!
# Paying for a spliced placement by independent blocks

On a tie-free witness the root and score tests equal one at their
prescribed values. Since the blocks lie in the spliced support, they
can be evaluated on the original draw. The node colours are one of
two choices for each fixed parent map.
-/

namespace Erdos77Bounds.EncodedTrace
open Finset Classical
noncomputable section

variable {V ι α : Type*} [DecidableEq V] [Fintype α]
  {I : Finset ι} {E : ι → Finset V} {c : V → Bool} {w : V → ℝ}
  {i : ι} {b : Bool} {P : Finset V} {q : ℝ}

omit [Fintype α] in
theorem support_eq {I' : Finset ι} {c' : V → Bool} {w' : V → ℝ}
    {i' : ι} {b' : Bool} {P' : Finset V} {q' : ℝ}
    (T : EncodedTrace α I E c w q i b P) (U : EncodedTrace α I' E c' w' q' i' b' P')
    (hφ : T.φ = U.φ) : P = P' := by
  ext x
  rw [T.cover,U.cover,hφ]

theorem colours_of_alternating (T : EncodedTrace α I E c w q i b P)
    (f : α → Bool) (halt : ∀ j, j ≠ T.root → f j ≠ f (T.par j)) :
    T.col = f ∨ T.col = fun j => !(f j) := by
  by_cases h : f T.root = b
  · exact .inl (T.colour_unique f h halt).symm
  have h' : (!(f T.root)) = b := by cases hf : f T.root <;> cases b <;> simp_all
  right
  symm
  apply T.colour_unique _ h'
  intro j hj he
  exact halt j hj (by simpa using congrArg Bool.not he)

theorem colours_of_reference {I' : Finset ι} {c' : V → Bool} {w' : V → ℝ}
    {i' : ι} {b' : Bool} {P' : Finset V} {q' : ℝ}
    (T : EncodedTrace α I E c w q i b P) (U : EncodedTrace α I' E c' w' q' i' b' P')
    (hroot : T.root = U.root) (hpar : T.par = U.par) :
    T.col = U.col ∨ T.col = fun j => !(U.col j) := by
  apply T.colours_of_alternating
  rw [hroot,hpar]
  exact U.alternate

variable [DecidableEq α] {m M : ℕ} {y z : Grid V M}

private theorem score_nonneg (B : Finset V) (b : Bool) (u : V) (r : Fin M)
    (y : Grid V M) : 0 ≤ scorePay B b u r y := by
  unfold scorePay
  apply mul_nonneg
  · split <;> norm_num
  exact prod_nonneg fun _ _ => by split <;> norm_num

/-- Pay the kernel at unmarked leaves, and one at all other nodes.
The right side depends only on the original values on the support. -/
theorem nodePay_bound (T : EncodedTrace α I E (gridColor (spliceGrid P y z))
      (gridWeight (spliceGrid P y z)) 1 i b P)
    (p : ℝ) (L : Finset α) (a : α → ℝ) (u : α → V) (t : Prop)
    (hn : gridNoTies (spliceGrid P y z)) (hm : ∀ j ∈ I, (E j).card = m)
    (hu : ∀ j, j ≠ T.root → u j ∈ E (T.φ j) ∩ E (T.φ (T.par j)))
    (hL : ∀ j ∈ L, j ≠ T.root ∧ j ∈ parentLeaves T.root T.par)
    (ha : ∀ j, j ∉ L → a j = 0)
    (ht : t → ∀ x ∈ E i, gridColor (spliceGrid P y z) x = b →
      1 < gridWeight (spliceGrid P y z) x) :
    (∏ j ∈ L, leafKernel (a j * tailFraction p (gridScore y (u j))^(m-1))) ≤
      ∏ j, nodePay p (nodeBlock E T.root T.par T.φ j) (a j) (j = T.root) t (T.col j) (u j) y := by
  let B := nodeBlock E T.root T.par T.φ
  let Y := spliceGrid P y z
  let K (j : α) := leafKernel (a j * tailFraction p (gridScore y (u j))^(m-1))
  have hcol (j : α) (x : V) (hx : x ∈ B j) : gridColor Y x = T.col j :=
    (T.mem_block.mp hx).2
  have hlabel (j : α) (hj : j ≠ T.root) : u j ∈ B j := (T.block_min hj (hu j hj)).1
  have hsame (j : α) (x : V) (hx : x ∈ B j) : Y x = y x :=
    if_pos (T.subset j (T.mem_block.mp hx).1)
  have hpoint (j : α) : (if j ∈ L then K j else 1) ≤
      nodePay p (B j) (a j) (j = T.root) t (T.col j) (u j) y := by
    rw [← nodePay_local (p := p) _ _ _ _ _ _ (hlabel j) Y y (hsame j)]
    unfold nodePay
    by_cases hj : j = T.root
    · subst j
      have hout : T.root ∉ L := fun h => (hL _ h).1 rfl
      rw [if_neg hout, if_pos rfl, rootPay_hit _ _ _ _ (hcol T.root)
        (fun h => T.terminal (ht h))]
    rw [if_neg hj]
    have hnn (r : Fin M) (_ : r ∈ (univ : Finset (Fin M))) :
        0 ≤ scorePay (B j) (T.col j) (u j) r Y *
          leafKernel (a j * tailFraction p r ^ ((B j).card - 1)) :=
      mul_nonneg (score_nonneg _ _ _ _ _) (leafKernel_nonneg _)
    apply le_trans _ (single_le_sum hnn (mem_univ (gridScore Y (u j))))
    obtain ⟨hx,hf,hmin⟩ := T.block_min hj (hu j hj)
    rw [scorePay_hit (B j) _ _ Y (hcol j) hn hx hf hmin, one_mul]
    by_cases hl : j ∈ L
    · have hcard : (B j).card = m :=
        (congrArg Finset.card (T.leaf_block (hL j hl).2)).trans (hm _ (T.assigned j))
      have hscore : gridScore Y (u j) = gridScore y (u j) :=
        congrArg (fun d : GridCoord M => d.2.2) (hsame j _ hx)
      rw [if_pos hl, hscore, hcard]
    · rw [if_neg hl, ha j hl, zero_mul]
      simp [leafKernel]
  have hprod := prod_le_prod
    (s := univ) (fun j _ => show 0 ≤ (if j ∈ L then K j else 1) from by
      split
      · exact leafKernel_nonneg _
      · exact zero_le_one)
    (fun j _ => hpoint j)
  rw [← prod_filter, filter_mem_eq_inter, univ_inter] at hprod
  exact hprod

end
end Erdos77Bounds.EncodedTrace

#print axioms Erdos77Bounds.EncodedTrace.colours_of_reference
#print axioms Erdos77Bounds.EncodedTrace.nodePay_bound
