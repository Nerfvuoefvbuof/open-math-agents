import GridSplit

/-!
# The cost of a free minimum in one block

Work with strict minima. The limit to a uniformly random permutation
discards score ties separately.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {M : ℕ}

def tailFraction (p : ℝ) (r : Fin M) : ℝ := 1-p*((r.val:ℝ)+1)/M

def afterScore (b : Bool) (r : Fin M) (d : GridCoord M) : Prop :=
  d.1 = b ∧ (d.2.1 = false ∨ r < d.2.2)

def rootBit (b : Bool) (t : Prop) (d : GridCoord M) : ℝ :=
  if d.1 = b ∧ (t → d.2.1 = false) then 1 else 0

theorem rootBit_sum (p : ℝ) (hM : 0 < M) (b : Bool) (t : Prop) :
    (∑ d : GridCoord M, gridAtom p d * rootBit b t d) =
      (if t then (1-p) else 1) / 2 := by
  have hm : 0 < (M : ℝ) := by positivity
  cases b <;> by_cases ht : t <;>
    simp [Fintype.sum_prod_type,rootBit,ht,gridAtom] <;> field_simp <;> ring

theorem afterScore_sum (p : ℝ) (b : Bool) (r : Fin M) :
    (∑ d : GridCoord M, gridAtom p d * if afterScore b r d then 1 else 0) =
      tailFraction p r / 2 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  have hf : (∑ z : Fin M, if r < z then (p/2)/(M:ℝ) else 0) =
      ((M : ℝ) - (r.val+1 : ℝ)) * (p/2/(M:ℝ)) := by
    rw [← sum_filter]
    rw [show univ.filter (fun z : Fin M => r < z) = Ioi r by ext z; simp]
    rw [sum_const,nsmul_eq_mul,Fin.card_Ioi]
    rw [show M - 1 - r.val = M - (r.val + 1) by omega,
      Nat.cast_sub (show r.val + 1 ≤ M from r.isLt), Nat.cast_add, Nat.cast_one]
  cases b <;>
    simp [Fintype.sum_prod_type,afterScore,gridAtom,mul_ite,hf,tailFraction] <;>
    field_simp <;> ring

theorem grid_factors (p : ℝ) (hM : 0 < M) (B : Finset V) (f : GridCoord M → ℝ) :
    (∑ y : Grid V M, gridMass p y * ∏ x ∈ B, f (y x)) =
      (∑ d, gridAtom p d * f d)^B.card := by
  rw [grid_blocks p hM B (fun x => {x}) (fun x y => f (y x))
    (by intro a _ b _ hab; simpa using hab)
    (by intro a _ y z hy; rw [hy a (mem_singleton_self a)])]
  simp only [grid_one p hM,prod_const]

def rootPay (B : Finset V) (b : Bool) (t : Prop) (y : Grid V M) : ℝ :=
  ∏ x ∈ B, rootBit b t (y x)

theorem rootPay_mean (p : ℝ) (hM : 0 < M) (B : Finset V) (b : Bool) (t : Prop) :
    (∑ y : Grid V M, gridMass p y * rootPay B b t y) =
      (if t then (1-p)^B.card else 1) / 2^B.card := by
  unfold rootPay
  rw [grid_factors p hM,rootBit_sum p hM,div_pow]
  split <;> simp

def scorePay (B : Finset V) (b : Bool) (u : V) (r : Fin M) (y : Grid V M) : ℝ :=
  (if y u = (b,true,r) then (1:ℝ) else 0) *
    ∏ x ∈ B.erase u, if afterScore b r (y x) then (1:ℝ) else 0

theorem scorePay_mean (p : ℝ) (B : Finset V) (b : Bool) (u : V)
    (hu : u ∈ B) (r : Fin M) :
    (∑ y : Grid V M, gridMass p y * scorePay B b u r y) =
      p/M * tailFraction p r ^ (B.card-1) / 2^B.card := by
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  let f := fun d : GridCoord M => if d = (b,true,r) then (1:ℝ) else 0
  let g := fun d : GridCoord M => if afterScore b r d then (1:ℝ) else 0
  change (∑ y : Grid V M, gridMass p y * (f (y u) * ∏ x ∈ B.erase u, g (y x))) = _
  rw [grid_independent p hM {u} (fun y => f (y u)) (fun y => ∏ x ∈ B.erase u, g (y x))
    (by intro y z h; rw [h u (mem_singleton_self u)])
    (by
      intro y z h
      apply prod_congr rfl
      intro x hx
      rw [h x (by simpa using (mem_erase.mp hx).1)]),
    grid_factors p hM,grid_one p hM,card_erase_of_mem hu]
  have hf : (∑ d, gridAtom p d * f d) = p/2/M := by simp [f,mul_ite,gridAtom]
  rw [hf,show (∑ d, gridAtom p d * g d) = tailFraction p r / 2 from afterScore_sum p b r,
    div_pow]
  have hc : (2:ℝ)^B.card = 2^(B.card-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr ⟨u,hu⟩)]
  rw [hc]
  ring

end
end Erdos77Bounds
#print axioms Erdos77Bounds.scorePay_mean
