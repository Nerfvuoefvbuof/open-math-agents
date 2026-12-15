import RiskSum
import GridDanger
import RareCases

/-!
# The small configurations that can be created by planting

A single clique meets the witness in at most one coordinate. For a
pair we charge only the case where neither clique meets the redrawn
block more than once.
-/

namespace Erdos77Bounds
open Finset Real Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] {M : ℕ}

def oneRisk (E : ι → Finset V) (S P R : Finset V) (i : ι) (y : Grid V M) :=
  E i ⊆ S ∧ (E i ∩ P).card ≤ 1 ∧ canPlantDanger E {i} (P ∪ R) y

def pairRisk [DecidableEq ι] (E : ι → Finset V) (U R : Finset V) (i j : ι) (y : Grid V M) :=
  E i ∪ E j ⊆ U ∧ (E i ∩ R).card ≤ 1 ∧ (E j ∩ R).card ≤ 1 ∧
    canPlantDanger E {i,j} R y

variable [Fintype V] {m H : ℕ} {p : ℝ} {I : Finset ι} {E : ι → Finset V}
    {S P R U : Finset V} {μ : Grid V M → ℝ}

structure HazardBound (E : ι → Finset V) (U : Finset V) (μ : Grid V M → ℝ)
    (H m : ℕ) (p : ℝ) : Prop where
  hm : 2 ≤ m
  heq : p = 10 * log m / m
  hp : 0 ≤ p
  hn : ∀ y, 0 ≤ μ y
  prob : ∀ (J : Finset ι) (R : Finset V), J.biUnion E \ R ⊆ U →
    let W := J.biUnion E \ R
    riskMass μ (canPlantDanger E J R) ≤
      exp (H:ℝ) * exp (2/(m:ℝ)^2) ^ W.card * 2 ^ J.card * ((1+p)/2)^W.card

theorem HazardBound.one (B : HazardBound E (S \ P) μ H m p)
    (i : ι) (he : (E i).card = m) {t : ℕ} (ht : (E i ∩ R).card ≤ t) :
    riskMass μ (oneRisk E S P R i) ≤
      exp (H:ℝ)*9*(4*(m:ℝ)^10) * (2^t / 2^m) := by
  by_cases hx : E i ⊆ S ∧ (E i ∩ P).card ≤ 1
  · let W := E i \ (P ∪ R)
    have hsub : W ⊆ S \ P := by
      intro x hx'
      obtain ⟨hi,hout⟩ := mem_sdiff.mp hx'
      exact mem_sdiff.mpr ⟨hx.1 hi,fun hp => hout (mem_union_left _ hp)⟩
    have hn : W.card ≤ 1*m := (card_le_card sdiff_subset).trans (by omega)
    have hcut : (E i ∩ (P ∪ R)).card ≤ t+1 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (by have := hx.2; omega)
    have hlow : 1*m ≤ W.card + (t+1) := by
      have h := card_sdiff_add_card_inter (E i) (P ∪ R)
      unfold W
      omega
    have h := B.prob {i} (P ∪ R) (by simpa only [singleton_biUnion] using hsub)
    simp only [singleton_biUnion,card_singleton] at h
    apply le_trans (risk_restrict B.hn (B := canPlantDanger E {i} (P ∪ R)) (fun _ hy => hy.2.2))
    apply le_trans h
    apply le_trans (risk_price B.hm (by decide : 1 ≤ 2) hn hlow B.heq B.hp)
    rw [pow_one,one_mul,pow_succ]
    exact le_of_eq (by ring)
  · have hh (y : Grid V M) : ¬oneRisk E S P R i y := fun h => hx ⟨h.1,h.2.1⟩
    simp only [riskMass,if_neg (hh _),sum_const_zero]
    positivity

theorem HazardBound.two [DecidableEq ι] (B : HazardBound E U μ H m p)
    (i j : ι) (hne : j ≠ i) (hi : (E i).card = m) (hj : (E j).card = m) :
    riskMass μ (pairRisk E U R i j) ≤
      exp (H:ℝ)*9*(16*(m:ℝ)^20) / 2^m * (2^(E i ∩ E j).card / 2^m) := by
  by_cases hx : E i ∪ E j ⊆ U ∧ (E i ∩ R).card ≤ 1 ∧ (E j ∩ R).card ≤ 1
  · let W := (E i ∪ E j) \ R
    have hsub : W ⊆ U := sdiff_subset.trans hx.1
    have hn : W.card ≤ 2*m := (card_le_card sdiff_subset).trans
      ((card_union_le _ _).trans (by omega))
    have hcut : ((E i ∪ E j) ∩ R).card ≤ 2 := by
      rw [union_inter_distrib_right]
      obtain ⟨_,h1,h2⟩ := hx
      exact (card_union_le _ _).trans (by omega)
    have hlow : 2*m ≤ W.card + ((E i ∩ E j).card+2) := by
      have := card_sdiff_add_card_inter (E i ∪ E j) R
      have := card_union_add_card_inter (E i) (E j)
      unfold W
      omega
    have h := B.prob {i,j} R (by simpa only [biUnion_insert,singleton_biUnion] using hsub)
    simp only [biUnion_insert,singleton_biUnion,card_insert_of_notMem
      (show i ∉ ({j} : Finset ι) from by simpa using hne.symm),card_singleton] at h
    apply le_trans (risk_restrict B.hn (B := canPlantDanger E {i,j} R) (fun _ hy => hy.2.2.2))
    apply le_trans h
    apply le_trans (risk_price B.hm le_rfl hn hlow B.heq B.hp)
    rw [pow_add,two_mul m,pow_add]
    exact le_of_eq (by ring)
  · have hh (y : Grid V M) : ¬pairRisk E U R i j y := fun h => hx ⟨h.1,h.2.1,h.2.2.1⟩
    simp only [riskMass,if_neg (hh _),sum_const_zero]
    positivity

end
end Erdos77Bounds
#print axioms Erdos77Bounds.HazardBound.two
