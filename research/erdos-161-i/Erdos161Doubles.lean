/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Doubles, red loads and separated groups
@Nerfvuoefvbuof with Codex
-/
import Erdos161Pairs

namespace Doubles161
open Finset
open scoped Classical
set_option maxHeartbeats 900000

/-- Local acceptance condition for the endpoint x, partner y, completion z. -/
def accepts (x y z τ : ℝ) : Prop :=
  y < x → x ≤ τ ∧ x < z

/-- The completion z vetoes an earlier pair only if it was early enough
    for both endpoints to have passed the pair test. -/
def acceptsThird (x y z τ : ℝ) : Prop :=
  ¬(x < z ∧ y < z ∧ x ≤ τ ∧ y ≤ τ)

theorem no_red (x y z τ : ℝ) (ne : x ≠ y)
    (hx : accepts x y z τ) (hy : accepts y x z τ)
    (hz : acceptsThird x y z τ) : False := by
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨a,b⟩ := hy h
    exact hz ⟨h.trans b,b,h.le.trans a,a⟩
  · obtain ⟨a,b⟩ := hx h
    exact hz ⟨b,h.trans b,a,h.le.trans a⟩

/-- Lower bound for the log gain of allowing the second endpoint. -/
theorem log_gain {x z : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    x*z ≤ Real.log ((1-x+x*z)/(1-x)) := by
  have hp : 0 < 1-x := by linarith
  have hq : 0 < 1-x+x*z := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h1
  rw [Real.log_div hq.ne' hp.ne']
  have h2 : (1-x)/(1-x+x*z) ≤ 1-x*z := by
    rw [div_le_iff₀ hq]
    have he : 1-x+x*z ≤ 1 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hx hz)]
  linarith

/-- Normalized gain integrand, with y = s x, c = w/s. -/
theorem gain_linear {c y f v : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (_hy : 0 ≤ y) (hy' : y ≤ 1-c)
    (hf : 1-y ≤ f) (hv : 1-c*y-c ≤ v) :
    1-c-y ≤ f*v := by
  have ha : 0 ≤ 1-c*y-c := by nlinarith
  have hb : 0 ≤ f := by linarith
  have h := mul_le_mul hf hv ha hb
  nlinarith [mul_nonneg hc (sq_nonneg y)]

theorem cubic {c : ℝ} :
    (1-c)*(1-c)^2/2 - (1-c)^3/3 = (1-c)^3/6 := by ring

/-- Tangent comparison. The log cost L is scaled by s squared. -/
theorem force {n s L a : ℝ} (_hn : 0 < n) (hs : 0 < s)
    (lower : n/s + (n*(s-1)-2*L)/s^2 ≤ a)
    (budget : 2*L < n*(s-1)) : n/s < a := by
  have h : 0 < (n*(s-1)-2*L)/s^2 := div_pos (by linarith) (by positivity)
  linarith

/-- The original graph has the diagonal included. Pruning a heavy atom. -/
theorem prune {a p d : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hat : a ≤ p)
    (hd : 2*p ≤ d) :
    (p-2*a*d+a^2)/(1-a)^2 ≤ (1-a)*p := by
  rw [div_le_iff₀ (by positivity : 0 < (1-a)^2)]
  have hp := ha.trans hat
  nlinarith only [mul_le_mul_of_nonneg_left hd ha, mul_le_mul_of_nonneg_left hat ha,
    mul_nonneg (mul_nonneg (sq_nonneg a) hp) (show 0 ≤ 3-a by linarith)]

theorem mean_score {p second : ℝ} (hv : p^2 ≤ second) :
    second - 2*(second-p^2) ≤ p^2 := by linarith

/-- If the maximum row covariance is large, a conditioning step
    increases the squared length of the mean vector. -/
theorem split_gain {p q old left right δ : ℝ}
    (hp : 0 < p) (hd : 0 < δ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ho : 0 ≤ old) (hl : left ≤ 2*p) (hr : right ≤ 2*p)
    (gain : old+δ*p ≤ q*left + (1-q)*right) :
    (δ/4 ≤ q ∧ old+δ*p/2 ≤ left) ∨
    (δ/4 ≤ 1-q ∧ old+δ*p/2 ≤ right) := by
  by_contra! h
  have aux : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → b ≤ 2*p →
      (δ/4 ≤ a → b < old+δ*p/2) → a*(b-old) < δ*p/2 := by
    intro a b ha ha' hb him
    by_cases h1 : δ/4 ≤ a
    · have h2 := him h1
      have h3 : a*(b-old) ≤ max 0 (b-old) := by
        rcases le_total b old with he|he
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha (by linarith)) (le_max_left _ _)
        · exact le_trans (by nlinarith : a*(b-old) ≤ b-old) (le_max_right _ _)
      exact lt_of_le_of_lt h3 (max_lt (by positivity) (by linarith))
    · nlinarith [mul_nonneg ha ho]
  have a := aux q left hq hq' hl h.1
  have b := aux (1-q) right (by linarith) (by linarith) hr h.2
  linarith

/-- The expected mass and graph energy bounds leave a strict margin. -/
theorem step {p ε d z mass energy : ℝ}
    (hp : 0 < p) (hpe : p ≤ ε) (he : ε ≤ 1/100)
    (hd : d ≤ 2*p) (hz : z = p+(1+20*ε)*p^2)
    (hm : 1-d-4*ε*p ≤ mass)
    (hen : energy ≤ p-2*p*d+(1+2*ε)*p^2) :
    energy-z*mass^2 ≤ -ε*p^2 := by
  have hε := hp.trans_le hpe
  have hzp : 0 < z := by rw [hz]; positivity
  have h1 : 1-2*(d+4*ε*p) ≤ mass^2 := by nlinarith [sq_nonneg (mass-1)]
  have h2 : d+4*ε*p ≤ 3*p := by nlinarith
  have h3 : (1+20*ε)*(d+4*ε*p) ≤ 4*ε := by
    have hh := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+20*ε by positivity)
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg p)
  have h5 := mul_le_mul_of_nonneg_left h1 hzp.le
  rw [hz] at h5 ⊢
  nlinarith only [h4,h5,hen, mul_nonneg hε.le (sq_nonneg p)]

theorem reciprocal {p u C : ℝ} (hp : 0 < p) (hu : 0 < u) (hc : 0 ≤ C)
    (h : u ≤ p+C*p^2) : 1/p-C ≤ 1/u := by
  have a : 0 < p+C*p^2 := by positivity
  apply le_trans _ (one_div_le_one_div_of_le hu h)
  field_simp
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg p)]


section
variable {ι : Type*} (D : Finset ι) (ok : ι → ι → Bool → Prop)

/-- ok i j b says the pair i allows endpoint b of group j. -/
noncomputable def allowed (j : ι) : Finset Bool :=
  univ.filter fun b => ∀ i ∈ D, i ≠ j → ok i j b

def legal (I : Finset ι) (X : ι → Finset Bool) : Prop :=
  ∀ i ∈ I, (X i).card = 2 → ∀ j ∈ I, i ≠ j → ∀ b ∈ X j, ok i j b

noncomputable def quota (j : ι) : ℕ :=
  if j ∈ D then 2 else min 1 (allowed D ok j).card

theorem exact_pairs (I : Finset ι) (sub : D ⊆ I)
    (valid : ∀ i ∈ D, (allowed D ok i).card = 2) :
    (∃ X : ι → Finset Bool, legal ok I X ∧ (∀ i ∈ I, (X i).card = 2 ↔ i ∈ D) ∧
        (∑ i ∈ I, (X i).card) = ∑ i ∈ I, quota D ok i) ∧
    (∀ X : ι → Finset Bool, legal ok I X → (∀ i ∈ I, (X i).card = 2 ↔ i ∈ D) →
        (∑ i ∈ I, (X i).card) ≤ ∑ i ∈ I, quota D ok i) := by
  have le : ∀ j, quota D ok j ≤ (allowed D ok j).card := by
    intro j
    by_cases hj : j ∈ D
    · simp [quota,hj,valid j hj]
    · simp [quota,hj]
  have iff : ∀ j, quota D ok j = 2 ↔ j ∈ D := by
    intro j
    by_cases hj : j ∈ D
    · simp [quota,hj]
    · rw [quota, if_neg hj]
      exact iff_of_false (by omega) hj
  constructor
  · choose X hx hcard using fun j => exists_subset_card_eq (le j)
    refine ⟨X,?_,fun i _ => (hcard i).symm ▸ iff i,sum_congr rfl (fun i _ => hcard i)⟩
    intro i hi ci j _ ne b hb
    exact (mem_filter.mp (hx j hb)).2 i ((iff i).mp ((hcard i).symm.trans ci)) ne
  · intro X hl eq
    apply sum_le_sum
    intro j hj
    by_cases he : j ∈ D
    · simp [quota,he,(eq j hj).mpr he]
    · have hs : X j ⊆ allowed D ok j := by
        intro b hb
        exact mem_filter.mpr ⟨mem_univ _,fun i hi hne =>
          hl i (sub hi) ((eq i (sub hi)).mpr hi) j hj hne b hb⟩
      have ht := card_le_univ (X j)
      simp only [Fintype.card_bool] at ht
      have hn := mt (eq j hj).mp he
      rw [quota, if_neg he]
      exact le_min (by omega) (card_le_card hs)
end

end Doubles161

#print axioms Doubles161.no_red
#print axioms Doubles161.log_gain
#print axioms Doubles161.gain_linear
#print axioms Doubles161.cubic
#print axioms Doubles161.force
#print axioms Doubles161.prune
#print axioms Doubles161.mean_score
#print axioms Doubles161.split_gain
#print axioms Doubles161.step
#print axioms Doubles161.reciprocal
#print axioms Doubles161.exact_pairs
