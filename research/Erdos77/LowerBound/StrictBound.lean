import TreePrice
import Outside
import PayMean
import PayWitness

/-!
# Fixed-placement bound in the finite independent experiment

Average first over the coordinates outside the witness and then over
its disjoint blocks. The suppression estimate is a hypothesis.
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι] {s M : ℕ}
    {I : Finset ι} {E : ι → Finset V} {h D H m : ℕ} {S : Finset V} {v : V}
    {f : Pointing (s+1)} {φ : Fin (s+1) → ι} {u : Fin (s+1) → V}
    {c : Fin (s+1) → Bool} {p ε : ℝ}

def nodeProduct (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h m : ℕ)
    (S : Finset V) (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (u : Fin (s+1) → V) (ε : ℝ) :=
  ∏ j, nodeBound p (placedBlock E f φ j)
    (labelIntensity (allowedCliques I E S) E (placedSupport E φ) m f u ε j)
    (j = f.1) (s+1 < h)

set_option maxHeartbeats 500000 in
theorem Geometry.strict_bound (label : ι → ι → V)
    (G : Geometry E f φ m (leafLabel label f φ) c) (hv : v ∈ placedSupport E φ)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 2 ≤ m)
    (hM : 0 < M) (hp : 0 < p) (hp1 : p < 1) (hε : ε ≤ 1)
    (ht : ∀ y : Grid V M, suppressed I E p h D H m S (placedSupport E φ) y
      (freeLeaves f) (leafLabel label f φ) ε) :
    strictCharge I E h D H S v label p f φ M ≤
      exp (1/10) * gridGuardedMass I E p h D H M (S \ placedSupport E φ) *
        (2 * nodeProduct I E p h m S f φ (leafLabel label f φ) ε) := by
  let P := placedSupport E φ
  let u := leafLabel label f φ
  let A := allowedCliques I E S
  let a := labelIntensity A E P m f u ε
  let K := exp (1/10) * gridGuardedMass I E p h D H M (S \ P)
  let F := fun y : Grid V M => reward I E h D H S v f φ u y
  let B := fun y : Grid V M => bothPay E p h f φ u a c y
  have ha (j) : 0 ≤ a j := labelIntensity_nonneg A P hε j
  have ha' (j) (hj : j ∉ freeLeaves f) : a j = 0 := if_neg hj
  have hK : 0 ≤ K := mul_nonneg (exp_pos _).le (gridQ_nonneg _ _ _ _ _ _ _ hp hp1)
  have hF : strictCharge I E h D H S v label p f φ M = ∑ y, gridMass p y * F y := by
    unfold strictCharge
    apply sum_congr rfl
    intro y _
    simp only [F,reward,u,freeLeaves,mul_ite,mul_zero]
  rw [hF,grid_split p hM P F]
  calc
    _ ≤ ∑ y, gridMass p y * (K * B y) := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (gridMass_nonneg hp hp1 _)
      apply G.outside hv he hm hp hp1 y (ht y) _ bothPay_nonneg
      intro z hn hy
      apply le_trans _ (G.pay_hit hy hn he p a ha')
      apply le_of_eq
      apply prod_congr rfl
      intro j hj
      simp only [a,labelIntensity, if_pos hj, A, P, u]
    _ = K * ∑ y, gridMass p y * B y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.pay_mean hM hp hp1 a ha h) hK

end
end Erdos77Bounds
#print axioms Erdos77Bounds.Geometry.strict_bound
