/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Red completion lists and separation
@Nerfvuoefvbuof with Codex
-/
import Erdos161Doubles

namespace Loads161
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

section
variable {I J : Type*} [Fintype I] [Fintype J]
variable (P : I → (I → J) → J → Prop)

/-- With the other group labels fixed, each source can use at least
    one label. Count the compatible assignments for this one source. -/
theorem count_one (i : I)
    (free : ∀ σ, ∃ c, P i (Function.update σ i c) c) :
    Fintype.card (I → J) ≤
      (∑ σ : I → J, ∑ c : J, if σ i = c ∧ P i σ c then 1 else 0) * Fintype.card J := by
  let S := (univ : Finset ((I → J) × J)).filter fun z => z.1 i = z.2 ∧ P i z.1 z.2
  choose f hf using free
  let g : (I → J) → S × J := fun σ =>
    (⟨(Function.update σ i (f σ), f σ),mem_filter.mpr
      ⟨mem_univ _,by simp,hf σ⟩⟩,σ i)
  have inj : Function.Injective g := by
    intro σ ρ he
    have h₁ : Function.update σ i (f σ) = Function.update ρ i (f ρ) :=
      congrArg (fun z : S × J => z.1.val.1) he
    have h₂ : σ i = ρ i := congrArg Prod.snd he
    funext j
    by_cases h : j = i
    · exact h ▸ h₂
    · simpa only [Function.update_of_ne h] using congrFun h₁ j
  have h := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod, Fintype.card_coe] at h
  unfold S at h
  rw [card_filter, Fintype.sum_prod_type] at h
  exact h

variable [Nonempty J]

/-- One label class can simultaneously use at least |I|/|J|² groups. -/
theorem simultaneous (free : ∀ i σ, ∃ c, P i (Function.update σ i c) c) :
    ∃ σ : I → J, ∃ c : J,
      Fintype.card I ≤ (univ.filter (fun i => σ i = c ∧ P i σ c)).card *
        (Fintype.card J)^2 := by
  let a (i : I) (σ : I → J) (c : J) : ℕ := if σ i = c ∧ P i σ c then 1 else 0
  let B := Fintype.card J
  have hb : 0 < B := Fintype.card_pos
  have h : Fintype.card I * Fintype.card (I → J) ≤
      (∑ σ : I → J, ∑ c : J, ∑ i : I, a i σ c) * B := by
    have u := sum_le_sum (s := univ) (fun i _ => count_one P i (free i))
    rw [sum_const, smul_eq_mul, card_univ, ← sum_mul, sum_comm] at u
    apply le_trans u
    apply le_of_eq
    congr 1
    exact sum_congr rfl (fun _ _ => sum_comm)
  by_contra! bad
  have step : ∀ σ : I → J, (∑ c : J, ∑ i : I, a i σ c) * B < Fintype.card I := by
    intro σ
    have hh : (∑ c : J, ∑ i : I, a i σ c) * B^2 < ∑ _c : J, Fintype.card I := by
      rw [sum_mul]
      refine sum_lt_sum_of_nonempty univ_nonempty fun c _ => ?_
      have z := bad σ c
      rw [card_filter] at z
      exact z
    rw [sum_const, smul_eq_mul, card_univ, sq, ← mul_assoc] at hh
    exact lt_of_mul_lt_mul_right (by rw [mul_comm _ (Fintype.card I)] at hh; exact hh)
      (Nat.zero_le _)
  have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun σ _ => step σ)
  rw [← sum_mul, sum_const, smul_eq_mul, card_univ, mul_comm _ (Fintype.card I)] at hh
  exact hh.not_ge h

/-- Each packet x specifies some pairs to be kept together.
    The hypothesis mono is the ordinary finite graph Ramsey input. -/
theorem select_packets {E X : Type*}
    (targets : I → E → Finset I) (used : I → X → E → Prop)
    (off : ∀ i e, i ∉ targets i e)
    (small : ∀ i e, (targets i e).card < Fintype.card J)
    (mono : ∀ i (f : E → J), ∃ x c, ∀ e, used i x e → f e = c) :
    ∃ A : Finset I, Fintype.card I ≤ A.card * (Fintype.card J)^2 ∧
      ∀ i ∈ A, ∃ x, ∀ e, used i x e → ∀ j ∈ A, j ∉ targets i e := by
  let ok (i : I) (σ : I → J) (c : J) :=
    ∃ x, ∀ e, used i x e → ∀ j ∈ targets i e, σ j ≠ c
  have free : ∀ i σ, ∃ c, ok i (Function.update σ i c) c := by
    intro i σ
    have miss : ∀ e, ∃ c, c ∉ (targets i e).image σ := by
      intro e
      by_contra! h
      have full : (univ : Finset J) ⊆ (targets i e).image σ := fun c _ => h c
      exact (small i e).not_ge (by simpa using (card_le_card full).trans card_image_le)
    choose f hf using miss
    obtain ⟨x,c,h⟩ := mono i f
    refine ⟨c,x,?_⟩
    intro e he j hj
    have hne : j ≠ i := by rintro rfl; exact off _ _ hj
    rw [Function.update_of_ne hne]
    exact fun eq => hf e (mem_image.mpr ⟨j,hj,eq.trans (h e he).symm⟩)
  obtain ⟨σ,c,hc⟩ := simultaneous ok free
  refine ⟨_,hc,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := (mem_filter.mp hi).2.2
  exact ⟨x,fun e he j hj h => hx e he j h (mem_filter.mp hj).2.1⟩
end

noncomputable def charge (s w : ℝ) :=
  min (1 - max (1-w/s) 0 ^ 3 / 6) (3*s*w/(s^2-1))

theorem lower {s w : ℝ} (hs : 2 ≤ s) (hw : 0 ≤ w) :
    min 1 (w/s) ≤ charge s w := by
  have hp : 0 < s := by linarith
  have hz := div_nonneg hw hp.le
  apply le_min
  · rcases le_total (w/s) 1 with h|h
    · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ 1-w/s)]
      nlinarith [mul_nonneg (show 0 ≤ 1-w/s by linarith)
        (show 0 ≤ 1-(1-w/s)^2 by nlinarith)]
    · rw [min_eq_left h, max_eq_right (by linarith : 1-w/s ≤ 0)]
      norm_num
  · apply le_trans (min_le_right _ _)
    rw [div_le_div_iff₀ hp (by nlinarith : 0 < s^2-1)]
    nlinarith [mul_nonneg hw (sq_nonneg s)]

/-- A fractional packing certifies a lower bound for every assignment.
    Only the incident pairs themselves need to satisfy the capacity. -/
theorem packing {T E : Type*} (R : Finset T) (G : Finset E)
    (incident : T → E → Prop) (w : T → ℝ) (f : T → E) {s : ℝ} (hs : 2 ≤ s)
    (ok : ∀ x ∈ R, f x ∈ G ∧ incident x (f x))
    (bounds : ∀ x ∈ R, 0 ≤ w x ∧ w x ≤ 1 / s)
    (cap : ∀ e ∈ G, (∑ x ∈ R with incident x e, w x) ≤ 1) :
    (∑ x ∈ R, w x) ≤ ∑ e ∈ G, charge s ((R.filter fun x => f x = e).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => (ok x hx).1) w]
  apply sum_le_sum
  intro e he
  apply le_trans _ (lower hs (Nat.cast_nonneg _))
  apply le_min
  · apply le_trans _ (cap e he)
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨a,b ▸ (ok x a).2⟩
    · exact fun x hx _ => (bounds x (mem_filter.mp hx).1).1
  · have u := sum_le_sum (s := R.filter fun x => f x = e)
      (fun x hx => (bounds x (mem_filter.mp hx).1).2)
    simpa only [sum_const, nsmul_eq_mul, mul_one_div] using u

open Nine161 Cover161

def table : ℕ → ℕ
  | 5 => 4
  | 6 => 10
  | _ => 0

def step (v a : ℕ) : Bool :=
  decide (a ≤ v → table v ≤
    (if a < 4 then 0 else H a) + 2 * a * C (v-a) + table (v-a))

theorem six : ∀ v a : Fin 7, step v.val a.val = true := by decide +kernel

theorem local_tests : ∀ i : Fin 14,
    4 * floorBlue (i.val+15) ≤ H (i.val+15) := by decide +kernel

/-- The total size e of the bad tags is at most three times the largest
    size q plus twice s. The middle two bounds count incoming arrows. -/
theorem bad_mass {e q s squares incoming : ℝ}
    (he : 0 ≤ e) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (sq : squares ≤ q*e)
    (lo : e^2-squares ≤ 2*incoming)
    (hi : incoming ≤ (q+s)*e) : e ≤ 3*q+2*s := by
  rcases eq_or_lt_of_le he with h|h
  · nlinarith
  apply le_of_mul_le_mul_right _ h
  linarith

/-- Cost of the out-neighbor pairs and of the incoming mass a. -/
theorem concentrated {N q a d total s : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a)
    (large : 2*N ≤ d*q) (hqa : 0 ≤ q)
    (cs : (N-q-a)^2 ≤ d*(2*total-q*a+(N-q-a)))
    (pass : 2*total < N*(s-1)) :
    (N-q)^2 + d*q < d*N*s := by
  have h := mul_lt_mul_of_pos_left pass hd
  nlinarith only [h, cs, mul_le_mul_of_nonneg_right large ha,
    mul_nonneg hqa ha, mul_nonneg hd.le ha, sq_nonneg a]

/-- In a maximum-outdegree deletion, u in-neighbors send at least
    u(u+1)/2 arrows back from the out-neighbors. -/
theorem cyclic {u v c fromIn : ℝ}
    (degree : fromIn ≤ u*v)
    (count : fromIn = u + u*(u-1)/2 + u*v - c) :
    u*(u+1) ≤ 2*c := by linarith

theorem back_edges {ι : Type*} (S : Finset ι) (u c : ι → ℝ)
    (h : ∀ i ∈ S, u i * (u i + 1) ≤ 2 * c i)
    (pos : ∀ i ∈ S, 0 ≤ u i) :
    (∑ i ∈ S, u i)^2 ≤ 2*(S.card : ℝ)*(∑ i ∈ S, c i) := by
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) u
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have s := sum_le_sum (s := S) (f := fun i => (u i)^2) (g := fun i => 2*c i)
    (fun i hi => by nlinarith [h i hi,pos i hi])
  rw [← mul_sum] at s
  nlinarith only [cs,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) S.card)]

/-- Numerical checks for red triples meeting exactly two classes. -/
def twoClass (v : ℕ) : Bool :=
  decide ((if v = 27 then 14*169+13*168 else v * ((v-1)^2 / 4)) +
    2 * floorBlue v ≤ 2 * H v)

theorem two_class_counts : ∀ i : Fin 14, twoClass (i.val+15) = true := by decide +kernel

theorem two_class_gap : ∀ a : Fin 28,
    a.val ≠ 14 → (a.val-1)*(27-a.val) ≤ 168 := by decide +kernel

end Loads161

#print axioms Loads161.count_one
#print axioms Loads161.simultaneous
#print axioms Loads161.lower
#print axioms Loads161.packing
#print axioms Loads161.six
#print axioms Loads161.local_tests
#print axioms Loads161.bad_mass
#print axioms Loads161.concentrated
#print axioms Loads161.cyclic
#print axioms Loads161.back_edges
#print axioms Loads161.select_packets
#print axioms Loads161.two_class_counts
#print axioms Loads161.two_class_gap
