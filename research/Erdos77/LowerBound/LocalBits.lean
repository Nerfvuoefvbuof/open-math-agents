import Cluster
import DrawProduct

/-!
# The fixed-support estimates in the actual Ramsey experiment

Use a factor of two for each free variable to majorize the event of
too many free variables. The other two tests use the same calculation
with factor one.
-/
open Finset Real Classical
namespace Erdos77Bounds
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] {p : ℝ}

theorem weighted_match (hp : 0 < p) (hp1 : p < 1) (P : Finset V)
    (a : V → Bool) (D : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    eventMass p (fun y => matchBits P a y ∧ manyBits P D y) ≤
      ((1+(2*t-1)*p)/2)^P.card / t^D := by
  have ht0 : 0 < t := by linarith
  let f := fun x u b => bitFactor t (a x) u b
  let g := fun y : Draw V => (∏ x ∈ P, f x (y.1 x) (y.2.1 x)) / t^D
  have hn (y : Draw V) : 0 ≤ g y := by
    apply div_nonneg _ (by positivity)
    apply prod_nonneg
    intro x _
    unfold f bitFactor
    split_ifs <;> linarith
  have hc (y : Draw V) (hy : matchBits P a y ∧ manyBits P D y) : 1 ≤ g y := by
    unfold g f
    rw [bitFactor_prod P a y hy.1]
    exact (one_le_div (by positivity : 0 < t^D)).mpr (pow_le_pow_right₀ ht hy.2)
  apply le_trans (eventMass_bound hp hp1 hn hc)
  simp only [g, ← mul_div_assoc, ← sum_div]
  rw [drawMass_product p P f]
  simp only [f, bitFactor_sum, prod_const, le_refl]

omit [Fintype V] [DecidableEq V] in
theorem match_congr (P : Finset V) (a : V → Bool) (D : ℕ)
    (y y' : Draw V) (hc : ∀ x ∈ P, y.1 x = y'.1 x)
    (hf : ∀ x ∈ P, y.2.1 x = y'.2.1 x) :
    (matchBits P a y ∧ manyBits P D y) ↔ (matchBits P a y' ∧ manyBits P D y') := by
  have he : (P.filter fun x => y.2.1 x = true) = P.filter fun x => y'.2.1 x = true :=
    filter_congr (fun x hx => by rw [hf x hx])
  unfold manyBits matchBits
  rw [he]
  refine and_congr_left fun _ => forall_congr' fun x => forall_congr' fun hx => ?_
  rw [hf x hx, hc x hx]

set_option maxHeartbeats 260000 in
theorem bit_bounds (I : Finset ι) (E : ι → Finset V) (h D H m : ℕ)
    {S : Finset V} {v : V} (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m)
    (heq : p = 10 * log m / m) (hd : 300 * log m ≤ D)
    (hv : v ∈ S) (ih : ∀ T ⊂ S, stableOn (scaleZ m) (guardedMass I E p h D H) T) :
    BitBounds (survives I E h (guardOn I E D H) (S.erase v)) p
      (guardedMass I E p h D H (S.erase v)) m D := by
  let Q := guardedMass I E p h D H (S.erase v)
  have hQ : 0 < Q := (ih _ (erase_ssubset hv)).1
  have hz : 1 ≤ scaleZ m := Real.one_le_exp (by positivity)
  have bound (P : Finset V) (hn : P.card ≤ m*m) (a : V → Bool) (d : ℕ) (t : ℝ)
      (ht : 1 ≤ t) :
      eventMass p (fun y => survives I E h (guardOn I E D H) (S.erase v) y ∧
        matchBits P a y ∧ manyBits P d y) ≤
        3 * Q * (((1+(2*t-1)*p)/2)^P.card / t^d) := by
    have hb := guarded_deletion I E p h D H hp hp1 hz hv ih P
      (fun y => matchBits P a y ∧ manyBits P d y) (match_congr P a d)
    have he : 0 ≤ eventMass p (fun y => matchBits P a y ∧ manyBits P d y) := by
      apply sum_nonneg
      intro y _
      split
      · exact (drawMass_pos hp hp1 y).le
      · exact le_rfl
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (z_size hm hn) hQ.le)
      (weighted_match hp hp1 P a d t ht) he (by positivity)
    apply le_trans _ hh
    apply le_trans _ hb
    apply le_of_eq
    apply sum_congr rfl
    intro y _
    split_ifs <;> rfl
  refine ⟨hQ.le,?_,?_⟩
  · intro P hn a
    have hx := bound P hn a 0 1 le_rfl
    norm_num [manyBits] at hx
    exact hx
  · intro P hc a
    have hn : P.card ≤ m*m := hc.le.trans (Nat.le_mul_of_pos_right _ hm)
    have hx := bound P hn a D 2 (by norm_num)
    rw [hc] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (heavy_size hm heq hp.le hd) (by positivity))

end
end Erdos77Bounds

#print axioms Erdos77Bounds.bit_bounds
