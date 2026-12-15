import PlantSuppression

/-!
# Reducing the planting loss to the average distortion on each active leaf

Weight the surviving configurations by the probability that no passing
test is marked and normalize. Above the target in the thinning argument
this new probability is dominated by exp(H) times the conditional law on
the surviving background. In each active group the coefficient of every
test is the same, so a uniform average over cliques suffices.
-/

namespace Erdos77Bounds
open Finset Real Classical
noncomputable section

section Distribution
variable {Ω τ : Type*} [Fintype Ω] [Fintype τ]

/-- The probability of losing the background or introducing a different
successful test under the planting kernel. -/
def testDistortion (bg : Ω → Prop) (test : τ → Ω → Prop) (K : τ → Ω → Ω → ℝ)
    (μ : Ω → ℝ) (i : τ) : ℝ :=
  ∑ w, μ w * ∑ z, if plantGood bg test i w z then 0 else K i w z

private def unmarkedWeight (p : Ω → ℝ) (bg : Ω → Prop)
    (test : τ → Ω → Prop) (mark : τ → ℝ) (t : ℝ) (w : Ω) : ℝ :=
  survivingMass p bg w * ∏ i, (1 - t * markedPass test mark w i)

omit [Fintype Ω] in
private lemma unmarkedWeight_interval {p : Ω → ℝ} (bg : Ω → Prop)
    (test : τ → Ω → Prop) {mark : τ → ℝ} {t : ℝ} (w : Ω)
    (hp : 0 ≤ p w) (hmark : ∀ i, mark i ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ unmarkedWeight p bg test mark t w ∧
      unmarkedWeight p bg test mark t w ≤ survivingMass p bg w := by
  have hb : 0 ≤ survivingMass p bg w := by unfold survivingMass; split <;> simp [hp]
  have hi (i : τ) : t * markedPass test mark w i ∈ Set.Icc (0:ℝ) 1 := by
    unfold markedPass
    split
    · exact ⟨mul_nonneg ht.1 (hmark i).1,
        (mul_le_of_le_one_left (hmark i).1 ht.2).trans (hmark i).2⟩
    · simp
  unfold unmarkedWeight
  have hn : ∀ i ∈ (univ : Finset τ), 0 ≤ 1 - t * markedPass test mark w i :=
    fun i _ => sub_nonneg.mpr (hi i).2
  refine ⟨mul_nonneg hb (prod_nonneg hn), mul_le_of_le_one_right hb ?_⟩
  exact prod_le_one hn (fun i _ => sub_le_self _ (hi i).1)

private lemma plantLoss_normalize (p : Ω → ℝ) (bg : Ω → Prop)
    (test : τ → Ω → Prop) (mark : τ → ℝ) (K : τ → Ω → Ω → ℝ)
    (t q : ℝ) (hq : 0 < q) (i : τ) :
    plantLoss p bg test mark K i t =
      q * testDistortion bg test K (fun w => unmarkedWeight p bg test mark t w / q) i := by
  rw [plantLoss, testDistortion, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← mul_assoc, mul_div_cancel₀ _ hq.ne', mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : plantGood bg test i w z <;> simp [h, unmarkedWeight]

end Distribution

variable {V ι α : Type*} [DecidableEq V] {M m H : ℕ} {p ε : ℝ}
    {A : Finset ι} {E : ι → Finset V} {P : Finset V}
    {L : Finset α} {u : α → V} {θ : α → ℝ}

private lemma leafMark_interval (A : Finset ι) (E : ι → Finset V) (P : Finset V)
    (u : α → V) (m : ℕ) (hθ : ∀ i, θ i ∈ Set.Icc (0:ℝ) 1) (i : α) :
    leafMark A E P u m θ i ∈ Set.Icc (0:ℝ) 1 := by
  unfold leafMark
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hθ i

/-- Each group contributes at most one to the overall intensity. -/
theorem leafTest_total_le (hp : 0 < p) (hp1 : p < 1)
    (hdeg : ∀ x, ((A.filter fun i => x ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1))
    (hL : L.card ≤ H) (P : Finset V) (u : α → V) (y : Grid V M)
    (hθ : ∀ i, θ i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, leafTestRate A E P L u p m y i * leafTestMark A E P L u m θ i) ≤ H := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : ↥L, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      let J := leafCandidates A E P (u i)
      let r := gridScore y (u i)
      have hcard : (J.card:ℝ) ≤ 2^(m-1) :=
        (Nat.cast_le.mpr (card_le_card leafCandidates_subset)).trans (hdeg (u i))
      have hrate : (tailFraction p r / 2)^(m-1) ≤ 1/(2:ℝ)^(m-1) := by
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_one₀ (plantTail_pos hp hp1 r).le
          (by unfold tailFraction; exact sub_le_self _ (by positivity))
      change (∑ _ : ↥J, (tailFraction p r / 2)^(m-1) * leafMark A E P u m θ i) ≤ 1
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      calc
        _ ≤ (J.card:ℝ) * (1/(2:ℝ)^(m-1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (mul_le_of_le_one_right
            (pow_nonneg (half_pos (plantTail_pos hp hp1 r)).le _)
            (leafMark_interval A E P u m hθ i).2).trans hrate
        _ ≤ _ := by
          rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
          exact hcard
    _ ≤ _ := by simpa using Nat.cast_le (α := ℝ) |>.mpr hL

private lemma leafTest_average_le (hp : 0 < p) (hp1 : p < 1)
    (m : ℕ) (y : Grid V M) (hθ : ∀ i, θ i ∈ Set.Icc (0:ℝ) 1)
    (F : LeafTest A E P L u → ℝ)
    (havg : ∀ i : ↥L,
      let J := leafCandidates A E P (u i)
      (2:ℝ)^(m-1)/(m:ℝ)^2 < J.card →
        (∑ j : ↥J, F ⟨i,j⟩) / J.card ≤ ε) :
    (∑ i, leafTestRate A E P L u p m y i * leafTestMark A E P L u m θ i * F i) ≤
      ε * (∑ i, leafTestRate A E P L u p m y i * leafTestMark A E P L u m θ i) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, mul_sum]
  apply sum_le_sum
  intro i _
  let J := leafCandidates A E P (u i)
  let r := gridScore y (u i)
  let c := (tailFraction p r / 2)^(m-1) * leafMark A E P u m θ i
  change (∑ j : ↥J, c * F ⟨i,j⟩) ≤ ε * ∑ _ : ↥J, c
  rw [← mul_sum, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  by_cases h : (J.card:ℝ) ≤ (2:ℝ)^(m-1)/(m:ℝ)^2
  · have hc : c = 0 := by
      unfold c leafMark
      rw [if_pos h, mul_zero]
    simp [hc]
  · have hc : 0 ≤ c := mul_nonneg
      (pow_nonneg (half_pos (plantTail_pos hp hp1 r)).le _)
      (leafMark_interval A E P u m hθ i).1
    have hj : 0 < (J.card:ℝ) := lt_of_le_of_lt (by positivity) (not_le.mp h)
    have hh := (div_le_iff₀ hj).mp (havg i (not_le.mp h))
    exact (mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring)

variable [Fintype V]

/-- Uniform average distortion for each sufficiently large group of
competitors under any dominated probability distribution. -/
def averageEstimate (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H m : ℕ)
    (S P : Finset V) (y : Grid V M) (L : Finset α) (u : α → V) (ε : ℝ) : Prop :=
  let A := allowedCliques I E S
  let bg := gridSurvives (M := M) I E h D H (S \ P)
  let test := leafTestPass A E P L u y
  let K := leafTestKernel A E P L u p y
  let Q := gridGuardedMass I E p h D H M (S \ P)
  ∀ μ : Grid V M → ℝ, (∀ w, 0 ≤ μ w) → (∑ w, μ w) = 1 →
    (∀ w, μ w ≤ Real.exp (H:ℝ) / Q * clearGrid I E p h D H (S \ P) w) →
    ∀ i : ↥L,
      let J := leafCandidates A E P (u i)
      (2:ℝ)^(m-1)/(m:ℝ)^2 < J.card →
        (∑ j : ↥J, testDistortion bg test K μ ⟨i,j⟩) / J.card ≤ ε

theorem lossEstimate_of_average {I : Finset ι} {h D : ℕ} {S : Finset V} {y : Grid V M}
    (hp : 0 < p) (hp1 : p < 1) (hε : 0 ≤ ε)
    (hdeg : ∀ x, ((I.filter fun i => x ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1))
    (hL : L.card ≤ H) (hQ : 0 < gridGuardedMass I E p h D H M (S \ P))
    (ha : averageEstimate I E p h D H m S P y L u ε) :
    lossEstimate I E p h D H m S P y L u ε := by
  intro θ hθ
  let A := allowedCliques I E S
  let bg := gridSurvives (M := M) I E h D H (S \ P)
  let test := leafTestPass A E P L u y
  let mark := leafTestMark A E P L u m θ
  let rate := leafTestRate A E P L u p m y
  let K := leafTestKernel A E P L u p y
  let total := ∑ i, rate i * mark i
  let slack := ε * total + 1/10
  let q := noMarked (survivingMass (gridMass p) bg) (markedPass test mark)
  let Q := gridGuardedMass I E p h D H M (S \ P)
  have hd : ∀ x, ((A.filter fun i => x ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1) := by
    intro x
    apply le_trans _ (hdeg x)
    exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  have ht0 : 0 ≤ total := sum_nonneg fun i _ => mul_nonneg
    (pow_nonneg (half_pos (plantTail_pos hp hp1 (gridScore y (u i.1)))).le _)
    (leafTestMark_interval A E P L u hθ i).1
  have htH : total ≤ H := leafTest_total_le hp hp1 hd hL P u y hθ
  have hs : 0 ≤ slack := by unfold slack; positivity
  have hz : q 0 = Q := by
    simp only [q, noMarked, zero_mul, sub_zero, prod_const_one, mul_one]
    rfl
  dsimp only
  intro t ht hgt
  change q 0 * Real.exp (-(total - slack)) < q t at hgt
  rw [hz] at hgt
  have hlow : Q * Real.exp (-(H:ℝ)) < q t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hQ.le) hgt
  have hqt : 0 < q t := lt_trans (mul_pos hQ (Real.exp_pos _)) hlow
  have hratio : 1 / q t ≤ Real.exp (H:ℝ) / Q := by
    rw [div_le_div_iff₀ hqt hQ, one_mul, mul_comm]
    rw [Real.exp_neg, ← div_eq_mul_inv] at hlow
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp hlow).le
  let Z := unmarkedWeight (gridMass p) bg test mark t
  let μ := fun w => Z w / q t
  have hZ (w) : 0 ≤ Z w ∧ Z w ≤ survivingMass (gridMass p) bg w :=
    unmarkedWeight_interval bg test w (gridMass_nonneg hp hp1 w)
      (leafTestMark_interval A E P L u hθ) ht
  have hμ (w) : 0 ≤ μ w := div_nonneg (hZ w).1 hqt.le
  have htotal : (∑ w, μ w) = 1 := by
    unfold μ
    rw [← Finset.sum_div]
    exact div_self hqt.ne'
  have hdom (w) : μ w ≤ Real.exp (H:ℝ) / Q * clearGrid I E p h D H (S \ P) w := by
    change Z w / q t ≤ _ * survivingMass (gridMass p) bg w
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul hratio (hZ w).2 (hZ w).1 (div_nonneg (Real.exp_pos _).le hQ.le)
  let F := testDistortion bg test K μ
  have hsum : (∑ i, rate i * mark i * F i) ≤ ε * total :=
    leafTest_average_le hp hp1 m y hθ F (ha μ hμ htotal hdom)
  change (∑ i, rate i * mark i * plantLoss (gridMass p) bg test mark K i t) ≤ slack * q t
  calc
    _ = (∑ i, rate i * mark i * F i) * q t := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [plantLoss_normalize _ _ _ _ _ _ _ hqt]
      change rate i * mark i * (q t * F i) = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hsum.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/10))) hqt.le

end
end Erdos77Bounds

#print axioms Erdos77Bounds.lossEstimate_of_average
