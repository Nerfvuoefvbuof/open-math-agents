import HazardCost
import PathCost
import RiskBudget

/-!
# Total risk of the hazards charged on the old configuration
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {M m H d c : ℕ}
    {p δ : ℝ} {I : Finset ι} {E : ι → Finset V} {S P R : Finset V}

def hazard (I : Finset ι) (E : ι → Finset V) (S P R : Finset V)
    (i : ι) (m H : ℕ) (y : Grid V M) :=
  ((nearRisk I E S P R i y ∨ crossRisk I E S P R y) ∨ twinsRisk I E (S \ P) R y) ∨
    pathDanger I E R (S \ P) m H y

variable [Fintype V] {μ : Grid V M → ℝ}

theorem FamilyBound.risk (F : FamilyBound I E m d c δ)
    (B : HazardBound E (S \ P) μ H m p) {i : ι} (hi : i ∈ I) (hR : R ⊆ E i)
    (hP : P.card ≤ H*m) (hH : H ≤ m) (hm : 24 ≤ m)
    (hbudget : (m:ℝ)^30 * ((m:ℝ)^13)^H * δ ≤ 1) :
    riskMass μ (hazard I E S P R i m H) ≤ 5/(m:ℝ) := by
  have hr : R.card ≤ m := (card_le_card hR).trans (F.size _ hi).le
  let A := nearRisk (M := M) I E S P R i
  let C := crossRisk (M := M) I E S P R
  let D := twinsRisk (M := M) I E (S \ P) R
  let Z := pathDanger (M := M) I E R (S \ P) m H
  have h1 := F.near B hi hR
  have h2 := F.cross B hr (hP.trans (Nat.mul_le_mul_right _ hH))
  have h3 := F.twins B hr
  have h4 := path_cost I E R (S \ P) μ B.hn B.hp B.hm B.heq hH hr
    F.size F.deg F.codeg F.cap F.small F.pos (fun J => B.prob J R)
  have hac : riskMass μ (fun w => A w ∨ C w) ≤ riskMass μ A + riskMass μ C :=
    risk_cases B.hn (fun _ hw => hw)
  have had : riskMass μ (fun w => (A w ∨ C w) ∨ D w) ≤
      riskMass μ (fun w => A w ∨ C w) + riskMass μ D := risk_cases B.hn (fun _ hw => hw)
  have haz : riskMass μ (hazard I E S P R i m H) ≤
      riskMass μ (fun w => (A w ∨ C w) ∨ D w) + riskMass μ Z :=
    risk_cases B.hn (fun _ hw => hw)
  apply le_trans _ (risk_budget (by exact_mod_cast hm) F.pos hbudget)
  exact haz.trans (add_le_add (had.trans (add_le_add (hac.trans (add_le_add h1 h2)) h3)) h4)

end
end Erdos77Bounds
#print axioms Erdos77Bounds.FamilyBound.risk
