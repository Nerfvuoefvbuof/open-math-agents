import GridAverage
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A numerical bound for the average cost of single intersections

Take a block of size m⁵, logarithmic density cost H and deletion factor
exp(2/m²). The candidate and incidence bounds give a coordinate mass
at most m⁻¹⁴. Each term of the block estimate other than the logarithm
is then at most m⁻².
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

private theorem single_eta_bound {m k : ℕ} {c : ℝ} (hm : 20 ≤ m)
    (hk : 2^(m-1) / (m : ℝ)^2 < k) (hc : c * (m : ℝ)^16 ≤ 2^(m-1)) :
    c / (((m-1 : ℕ) : ℝ) * k) ≤ 1 / (m : ℝ)^14 := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : 1 ≤ ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m-1 by omega)
  have hk0 : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hprod : c * (m : ℝ)^14 ≤ k := by
    apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ)^2 by positivity)
    rw [mul_assoc, ← pow_add]
    exact hc.trans ((div_lt_iff₀ (by positivity)).mp hk).le
  rw [div_le_div_iff₀ (mul_pos (zero_lt_one.trans_le hn) hk0) (by positivity), one_mul]
  exact hprod.trans (le_mul_of_one_le_left hk0.le hn)

private theorem single_block_bound {m H : ℕ} {η : ℝ} (hm : 20 ≤ m) (hh : H ≤ m)
    (hη : η ≤ 1 / (m : ℝ)^14) :
    3 * ((m-1 : ℕ) : ℝ) * ((H : ℝ) / (↑(m^5) : ℝ) + log (exp (2 / (m : ℝ)^2)) +
      (↑(m^5) : ℝ) * (↑(H*m) : ℝ) * η + ((m^5).choose 2 : ℝ) * η) ≤ 15 / (m : ℝ) := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans_le hm1
  have hH : (H : ℝ) ≤ m := by exact_mod_cast hh
  have hcost : (H : ℝ) / (↑(m^5) : ℝ) ≤ 1 / (m : ℝ)^2 := by
    rw [Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (m : ℝ) * m^2 := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = (m : ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hm1 (by decide)
  have hsize : (↑(m^5) : ℝ) * (↑(H*m) : ℝ) ≤ (m : ℝ)^12 := by
    rw [Nat.cast_pow,Nat.cast_mul]
    calc
      _ ≤ (m : ℝ)^5 * (m*m) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hH hm0.le) (by positivity)
      _ = (m : ℝ)^7 := by ring
      _ ≤ _ := pow_le_pow_right₀ hm1 (by decide)
  have hpairs : ((m^5).choose 2 : ℝ) ≤ (m : ℝ)^12 := by
    calc
      _ ≤ ((m : ℝ)^5)^2 := by exact_mod_cast Nat.choose_le_pow (m^5) 2
      _ = (m : ℝ)^10 := by ring
      _ ≤ _ := pow_le_pow_right₀ hm1 (by decide)
  have hsmall (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ (m : ℝ)^12) :
      a * η ≤ 1 / (m : ℝ)^2 := by
    calc
      _ ≤ a * (1 / (m : ℝ)^14) := mul_le_mul_of_nonneg_left hη ha
      _ ≤ (m : ℝ)^12 * (1 / (m : ℝ)^14) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by field_simp
  rw [Real.log_exp]
  have h1 := hsmall _ (by positivity) hsize
  have h2 := hsmall _ (by positivity) hpairs
  have hn : ((m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  calc
    _ ≤ 3 * ((m-1 : ℕ) : ℝ) * (5 / (m : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (add_le_add (add_le_add (add_le_add hcost le_rfl) h1) h2).trans_eq (by ring)
    _ ≤ 3 * (m : ℝ) * (5 / (m : ℝ)^2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
    _ = _ := by field_simp; norm_num

variable {V ι α : Type*} [DecidableEq V] [Fintype V] {M : ℕ} {p : ℝ}

theorem grid_single_price (I : Finset ι) (E : ι → Finset V) (h D H m : ℕ)
    (U : Finset V) (hp : 0 < p) (hp' : p ≤ 1/3) (hm : 0 < M)
    (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H) (he : ∀ i ∈ I, (E i).card ≤ m)
    (hs : ∀ T ⊆ U, stableOn (exp (2 / (m : ℝ)^2)) (gridGuardedMass I E p h D H M) T)
    (μ : Grid V M → ℝ) (hμ : ∀ w, 0 ≤ μ w) (htotal : ∑ w, μ w = 1)
    (hchange : ∀ w, μ w ≤ exp H / gridGuardedMass I E p h D H M U *
      (if gridSurvives I E h D H U w then gridMass p w else 0))
    (J : Finset α) (R : α → Finset V) (b : α → Bool) (r : α → Fin M) (c : ℝ)
    (hR : ∀ i ∈ J, (R i).card = m-1)
    (hc : ∀ u, ((J.filter fun i => u ∈ R i).card : ℝ) ≤ c)
    (hm20 : 20 ≤ m) (hHm : H ≤ m) (hj : 2^(m-1) / (m : ℝ)^2 < J.card)
    (hc16 : c * (m : ℝ)^16 ≤ 2^(m-1)) :
    (∑ i ∈ J, ∑ w, μ w * gridSingleMass I E p h D H U (R i) (b i) (r i) w) / J.card ≤
      15 / (m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hj0 : 0 < (J.card : ℝ) := lt_trans (by positivity) hj
  have hj' : J.Nonempty := card_pos.mp (by exact_mod_cast hj0)
  have hz : 1 ≤ exp (2 / (m : ℝ)^2) := one_le_exp (by positivity)
  have ht : 0 < m^5 := by positivity
  have havg := grid_single_average I E h D H m U hp hp' hm h₂ hH he hz hs
    μ H ht hμ htotal (Nat.cast_nonneg _) hchange J R b r c hj' (by omega) hR hc
  exact havg.trans (single_block_bound hm20 hHm (single_eta_bound hm20 hj hc16))

end
end Erdos77Bounds

#print axioms Erdos77Bounds.grid_single_price
