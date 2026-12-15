import Hazards

/-!
# Union bounds for single cliques and overlapping pairs
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

theorem risk_count {Ω α : Type*} [Fintype Ω] {μ : Ω → ℝ} (hn : ∀ y, 0 ≤ μ y)
    (J : Finset α) (B : α → Ω → Prop) {d n : ℝ} (hJ : (J.card : ℝ) ≤ n)
    (hd : 0 ≤ d) (hb : ∀ i ∈ J, riskMass μ (B i) ≤ d) :
    riskMass μ (fun y => ∃ i ∈ J, B i y) ≤ n*d := by
  apply le_trans (risk_union hn J B (fun _ => d) (fun _ h => h) hb)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hJ hd

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {M m H d c : ℕ}
    {p δ : ℝ} {I : Finset ι} {E : ι → Finset V} {S P R : Finset V}

structure FamilyBound (I : Finset ι) (E : ι → Finset V) (m d c : ℕ) (δ : ℝ) : Prop where
  size : ∀ i ∈ I, (E i).card = m
  deg : ∀ x, (I.filter fun i => x ∈ E i).card ≤ d
  codeg : ∀ x z, x ≠ z → (I.filter fun i => x ∈ E i ∧ z ∈ E i).card ≤ c
  overlap : ∀ i ∈ I, (∑ j ∈ neighbours I E i, (2:ℝ)^(E i ∩ E j).card / 2^m) ≤ δ
  cap : (d:ℝ)/2^m ≤ 1
  small : (c:ℝ) ≤ d*δ
  pos : 0 ≤ δ

def nearRisk (I : Finset ι) (E : ι → Finset V) (S P R : Finset V) (i : ι) (y : Grid V M) :=
  ∃ j ∈ neighbours I E i, oneRisk E S P R j y

def crossRisk (I : Finset ι) (E : ι → Finset V) (S P R : Finset V) (y : Grid V M) :=
  ∃ x ∈ R, ∃ z ∈ P, x ≠ z ∧ ∃ a ∈ I.filter (fun a => x ∈ E a ∧ z ∈ E a),
    (E a ∩ R).card ≤ 1 ∧ oneRisk E S P R a y

def twinsRisk (I : Finset ι) (E : ι → Finset V) (U R : Finset V) (y : Grid V M) :=
  ∃ x ∈ R, ∃ i ∈ fromVar I E x, ∃ j ∈ neighbours I E i, pairRisk E U R i j y

variable [Fintype V] {μ : Grid V M → ℝ}

theorem FamilyBound.near (F : FamilyBound I E m d c δ)
    (B : HazardBound E (S \ P) μ H m p) {i : ι} (hi : i ∈ I) (hR : R ⊆ E i) :
    riskMass μ (nearRisk I E S P R i) ≤ exp (H:ℝ)*9*(4*(m:ℝ)^10)*δ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (F.overlap i hi) (by positivity))
  rw [mul_sum]
  apply risk_union B.hn _ (oneRisk E S P R) _ (fun _ h => h)
  intro j hj
  apply B.one j (F.size j (mem_filter.mp hj).1)
  rw [inter_comm]
  exact card_le_card (inter_subset_inter hR Subset.rfl)

theorem FamilyBound.twins (F : FamilyBound I E m d c δ)
    (B : HazardBound E (S \ P) μ H m p) (hR : R.card ≤ m) :
    riskMass μ (twinsRisk I E (S \ P) R) ≤
      m*(exp (H:ℝ)*9*(16*(m:ℝ)^20)*δ) := by
  have hd := F.pos
  unfold twinsRisk
  apply risk_count B.hn R _ (by exact_mod_cast hR) (by positivity)
  intro x _
  let K := exp (H:ℝ)*9*(16*(m:ℝ)^20)
  have hk : 0 ≤ K := by unfold K; positivity
  apply le_trans _ (show (d:ℝ)*(K/2^m*δ) ≤ K*δ by
    rw [show (d:ℝ)*(K/2^m*δ) = (d/2^m)*(K*δ) by ring]
    exact mul_le_of_le_one_left (by positivity) F.cap)
  apply risk_count B.hn _ _ (by exact_mod_cast F.deg x) (by positivity)
  intro i hi
  have hI := (mem_filter.mp hi).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (F.overlap i hI) (by positivity : 0 ≤ K/2^m))
  rw [mul_sum]
  apply risk_union B.hn _ (pairRisk E (S \ P) R i) _ (fun _ h => h)
  intro j hj
  obtain ⟨hJ,hne,_⟩ := mem_filter.mp hj
  exact B.two i j hne (F.size i hI) (F.size j hJ)

theorem FamilyBound.cross (F : FamilyBound I E m d c δ)
    (B : HazardBound E (S \ P) μ H m p) (hR : R.card ≤ m) (hP : P.card ≤ m*m) :
    riskMass μ (crossRisk I E S P R) ≤
      m*(m:ℝ)^2 * δ * (exp (H:ℝ)*9*(8*(m:ℝ)^10)) := by
  have hd := F.pos
  let K := exp (H:ℝ)*9*(8*(m:ℝ)^10)
  have hk : 0 ≤ K := by unfold K; positivity
  change _ ≤ (m:ℝ)*(m:ℝ)^2 * δ * K
  rw [mul_assoc,mul_assoc]
  unfold crossRisk
  apply risk_count B.hn R _ (by exact_mod_cast hR) (by positivity)
  intro x _
  apply risk_count B.hn P _ (by rw [sq]; exact_mod_cast hP) (by positivity)
  intro z _
  by_cases hx : x = z
  · simp only [riskMass,hx,ne_eq,not_true_eq_false,false_and,if_false,sum_const_zero]
    positivity
  have hsmall : (c:ℝ)/2^m ≤ δ := by
    apply le_trans (div_le_div_of_nonneg_right F.small (by positivity))
    rw [mul_comm,mul_div_assoc]
    exact mul_le_of_le_one_right hd F.cap
  apply le_trans _ (show (c:ℝ)*(K/2^m) ≤ δ*K by
    rw [show (c:ℝ)*(K/2^m) = (c/2^m)*K by ring]
    exact mul_le_mul_of_nonneg_right hsmall hk)
  simp only [hx,ne_eq,not_false_eq_true,true_and]
  apply risk_count B.hn _ _ (by exact_mod_cast F.codeg x z hx) (by positivity)
  intro i hi
  by_cases hle : (E i ∩ R).card ≤ 1
  · apply le_trans (risk_restrict B.hn (B := oneRisk E S P R i) (fun _ h => h.2))
    apply le_trans (B.one i (F.size i (mem_filter.mp hi).1) hle)
    unfold K
    exact le_of_eq (by ring)
  · simp only [riskMass,hle,false_and,if_false,sum_const_zero]
    positivity

end
end Erdos77Bounds
#print axioms Erdos77Bounds.FamilyBound.cross
