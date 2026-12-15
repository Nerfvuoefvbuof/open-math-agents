import WeightedPlacements

/-!
# Loss from deleting unavailable leaf competitors

At a fixed label only competitors avoiding the other coordinates of a
witness can be used. A codegree estimate bounds their deficit. Labels
with very few remaining choices can be omitted from the planting test
entirely. A uniform multiplicative slack also allows a fractional loss
in the intensity of the remaining tests.
-/

namespace Erdos77Bounds

open Finset Real

variable {V ι α : Type*} [DecidableEq V]

/-- Available cliques whose only variable on the witness is the label. -/
def leafCandidates (I : Finset ι) (E : ι → Finset V) (P : Finset V) (u : V) :=
  I.filter fun i => E i ∩ P = {u}

/-- Skip sparse labels and apply the fractional planting error at the rest. -/
noncomputable def candidateIntensity (I : Finset ι) (E : ι → Finset V)
    (P : Finset V) (m : ℕ) (ε : ℝ) (u : V) : ℝ :=
  let n : ℝ := (leafCandidates I E P u).card
  if n ≤ (2:ℝ)^(m-1)/(m:ℝ)^2 then 0 else (1-ε) * (n / (2:ℝ)^(m-1))

variable {m D H : ℕ} {ε : ℝ} {I : Finset ι} {E : ι → Finset V} {P : Finset V} {u : V}

theorem leafCandidates_subset :
    leafCandidates I E P u ⊆ I.filter (fun i => u ∈ E i) := by
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, (mem_inter.mp (eq_singleton_iff_unique_mem.mp he).1).1⟩

/-- Every discarded choice contains a second variable of the witness. -/
theorem leafCandidates_deficit (hu : u ∈ P)
    (hco : ∀ x y, x ≠ y → (I.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ D) :
    (I.filter fun i => u ∈ E i).card ≤ (leafCandidates I E P u).card + P.card * D := by
  classical
  let F (y : V) := if u = y then ∅ else I.filter fun i => u ∈ E i ∧ y ∈ E i
  have hf : (P.biUnion F).card ≤ P.card * D := by
    apply card_biUnion_le_card_mul
    intro y _
    unfold F
    split
    · simp
    · exact hco u y (by assumption)
  have hsub : I.filter (fun i => u ∈ E i) ⊆ leafCandidates I E P u ∪ P.biUnion F := by
    intro i hi
    obtain ⟨hi, him⟩ := mem_filter.mp hi
    apply mem_union.mpr
    by_cases h : E i ∩ P = {u}
    · exact .inl (mem_filter.mpr ⟨hi, h⟩)
    have hex : ∃ y ∈ E i ∩ P, y ≠ u := by
      by_contra! hy
      exact h (eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨him, hu⟩, hy⟩)
    obtain ⟨y, hy, hyu⟩ := hex
    obtain ⟨hyi, hyp⟩ := mem_inter.mp hy
    right
    apply mem_biUnion.mpr
    refine ⟨y, hyp, ?_⟩
    simp only [F, if_neg hyu.symm]
    exact mem_filter.mpr ⟨hi, him, hyi⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left hf _))

private lemma leafRatio_error {x y q : ℝ} (hq : 0 < q) (hm : 1 ≤ m)
    (hD : (D:ℝ) * (m:ℝ)^4 ≤ q) (hxy : x ≤ y + (m:ℝ)^2 * D) :
    x / q ≤ y / q + 1 / (m:ℝ)^2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_div_of_nonneg_right hxy hq.le).trans
  rw [add_div]
  apply add_le_add_right
  rw [div_le_div_iff₀ hq (by positivity)]
  linarith

private lemma leaf_g_error {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hz : 0 ≤ z) (hloss : x ≤ y + 2*z) :
    g y ≤ Real.exp z * g x := by
  have hdiff := g_lipschitz hy hx
  rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hdiff
  have hlow : 1/2 ≤ g x := by linarith [g_linear x]
  calc
    _ ≤ (z+1) * g x := by
      nlinarith [(le_abs_self _).trans hdiff, mul_le_mul_of_nonneg_left hlow hz]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (g_nonneg _)

theorem individual_leaf_loss (hm : 1 ≤ m) (hP : P.card ≤ m*m) (hu : u ∈ P)
    (hco : ∀ x y, x ≠ y → (I.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ D)
    (hD : (D:ℝ) * (m:ℝ)^4 ≤ (2:ℝ)^(m-1))
    (hd : ((I.filter fun i => u ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1))
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    g (candidateIntensity I E P m ε u) ≤
      Real.exp (1/(m:ℝ)^2 + ε) * leafWeight I E m u := by
  let x : ℝ := (I.filter fun i => u ∈ E i).card
  let y : ℝ := (leafCandidates I E P u).card
  let q := (2:ℝ)^(m-1)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hq : 0 < q := by unfold q; positivity
  have hyx : y ≤ x := by
    unfold x y
    exact_mod_cast card_le_card (leafCandidates_subset (I := I) (E := E) (P := P) (u := u))
  have hyx' := div_le_div_of_nonneg_right hyx hq.le
  have hx1 : x / q ≤ 1 := (div_le_one hq).mpr hd
  have hy0 : 0 ≤ y / q := by positivity
  have hl : x ≤ y + (m:ℝ)^2 * D := by
    have h := (leafCandidates_deficit hu hco).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right D hP) _)
    rw [sq]
    unfold x y
    exact_mod_cast h
  have herr := leafRatio_error hq hm hD hl
  change g (if y ≤ q / (m:ℝ)^2 then 0 else (1-ε) * (y / q)) ≤
    Real.exp (1/(m:ℝ)^2 + ε) * g (x / q)
  split
  · rename_i hsmall
    have hthin : y / q ≤ 1 / (m:ℝ)^2 := by
      rw [div_le_iff₀ hq, div_mul_eq_mul_div, one_mul]
      exact hsmall
    exact leaf_g_error (by positivity) hx1 le_rfl (by positivity) (by positivity) (by linarith)
  · have hy1 := hyx'.trans hx1
    apply leaf_g_error (by positivity) hx1
      (mul_nonneg (sub_nonneg.mpr hε') hy0)
      ((mul_le_of_le_one_left hy0 (by linarith)).trans hyx') (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hy1 hε, show 0 ≤ 1/(m:ℝ)^2 by positivity]

/-- All sparse and deleted labels together cost a single exponential
factor. No injectivity assumption on the labels is needed here. -/
theorem aggregate_leaf_loss (hm : 1 ≤ m) (hP : P.card ≤ m*m)
    (hco : ∀ x y, x ≠ y → (I.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ D)
    (hD : (D:ℝ) * (m:ℝ)^4 ≤ (2:ℝ)^(m-1))
    (hd : ∀ u, ((I.filter fun i => u ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1))
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (L : Finset α) (hL : L.card ≤ H)
    (label : α → V) (hlab : ∀ x ∈ L, label x ∈ P) :
    (∏ x ∈ L, g (candidateIntensity I E P m ε (label x))) ≤
      Real.exp ((H:ℝ) * (1/(m:ℝ)^2 + ε)) * ∏ x ∈ L, leafWeight I E m (label x) := by
  calc
    _ ≤ ∏ x ∈ L, Real.exp (1/(m:ℝ)^2 + ε) * leafWeight I E m (label x) :=
      prod_le_prod (fun _ _ => g_nonneg _) (fun x hx =>
        individual_leaf_loss hm hP (hlab x hx) hco hD (hd _) hε hε')
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun _ _ => g_nonneg _))
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (by positivity)

end Erdos77Bounds

#print axioms Erdos77Bounds.aggregate_leaf_loss
