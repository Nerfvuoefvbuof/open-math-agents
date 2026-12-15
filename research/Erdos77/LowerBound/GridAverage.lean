import GridSingle

/-!
# Average single-hit risk over a family of candidates

Choosing a candidate uniformly and then one of its coordinates uniformly
gives each coordinate a mass proportional to its incidence count. The
block estimate for this distribution controls the average cost of all
single hits, even when different candidates overlap.
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {V ι α : Type*} [DecidableEq V] [Fintype V] {M t : ℕ} {p z : ℝ}

def incidenceDraw (J : Finset α) (R : α → Finset V) (n : ℕ) (u : V) : ℝ :=
  ((J.filter fun i => u ∈ R i).card : ℝ) / ((n : ℝ) * J.card)

theorem incidenceDraw_mean (J : Finset α) (R : α → Finset V) (n : ℕ) (f : V → ℝ) :
    (∑ u, incidenceDraw J R n u * f u) =
      (∑ i ∈ J, ∑ u ∈ R i, f u) / ((n : ℝ) * J.card) := by
  simp only [incidenceDraw, div_mul_eq_mul_div, ← sum_div]
  congr 1
  calc
    _ = ∑ u : V, ∑ i ∈ J, if u ∈ R i then f u else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      simp

theorem incidenceDraw_total (J : Finset α) (R : α → Finset V) {n : ℕ}
    (hj : J.Nonempty) (hn : 0 < n) (hR : ∀ i ∈ J, (R i).card = n) :
    (∑ u, incidenceDraw J R n u) = 1 := by
  have hJ : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hj
  have he : (∑ i ∈ J, ∑ _u ∈ R i, (1 : ℝ)) = (n : ℝ) * J.card := by
    calc
      _ = ∑ _i ∈ J, (n : ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_const, hR i hi, nsmul_eq_mul, mul_one]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have h := incidenceDraw_mean J R n (fun _ => 1)
  rw [he, div_self (by positivity)] at h
  simpa only [mul_one] using h

def gridSingleMass (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H : ℕ)
    (U R : Finset V) (b : Bool) (r : Fin M) (w : Grid V M) : ℝ :=
  ∑ v, if ∃ T ⊆ U, ¬gridSurvives I E h D H T v ∧ (T ∩ R).card = 1 then
    plantKernel p R b r w v else 0

theorem grid_single_average (I : Finset ι) (E : ι → Finset V) (h D H m : ℕ)
    (U : Finset V) (hp : 0 < p) (hp' : p ≤ 1/3) (hm : 0 < M)
    (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H) (he : ∀ i ∈ I, (E i).card ≤ m)
    (hz : 1 ≤ z) (hs : ∀ T ⊆ U, stableOn z (gridGuardedMass I E p h D H M) T)
    (μ : Grid V M → ℝ) (C : ℝ) (ht : 0 < t)
    (hμ : ∀ w, 0 ≤ μ w) (htotal : ∑ w, μ w = 1) (hC : 0 ≤ C)
    (hchange : ∀ w, μ w ≤ exp C / gridGuardedMass I E p h D H M U *
      (if gridSurvives I E h D H U w then gridMass p w else 0))
    (J : Finset α) (R : α → Finset V) (b : α → Bool) (r : α → Fin M) (c : ℝ)
    (hj : J.Nonempty) (hn : 0 < m-1) (hR : ∀ i ∈ J, (R i).card = m-1)
    (hc : ∀ u, ((J.filter fun i => u ∈ R i).card : ℝ) ≤ c) :
    let η := c / (((m-1 : ℕ) : ℝ) * J.card)
    (∑ i ∈ J, ∑ w, μ w * gridSingleMass I E p h D H U (R i) (b i) (r i) w) / J.card ≤
      3 * ((m-1 : ℕ) : ℝ) *
        (C / t + log z + (t : ℝ) * (↑(H*m) : ℝ) * η + (t.choose 2 : ℝ) * η) := by
  intro η
  let n := m-1
  let draw := incidenceDraw J R n
  let risk := gridRisk I E p h D H U (M := M)
  let loss := fun i => gridSingleMass I E p h D H U (R i) (b i) (r i)
  have hJ : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hj
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd (u : V) : 0 ≤ draw u := by unfold draw incidenceDraw; positivity
  have hatom (u : V) : draw u ≤ η := div_le_div_of_nonneg_right (hc u) (by positivity)
  have hη : 0 ≤ η := by
    obtain ⟨i,hi⟩ := hj
    obtain ⟨u,_⟩ := card_pos.mp (hn.trans_eq (hR i hi).symm)
    exact (hd u).trans (hatom u)
  have hb := gridRisk_block_log I E h D H m U hp (by linarith) hm h₂ hH he hz hs
    μ draw C η ht hμ htotal hd (incidenceDraw_total J R hj hn hR) hη hatom hC hchange
  have hpoint (w : Grid V M) :
      (∑ i ∈ J, loss i w) / J.card ≤ 3 * (n : ℝ) * ∑ u, draw u * risk w u := by
    unfold draw
    rw [incidenceDraw_mean]
    calc
      _ ≤ (∑ i ∈ J, 3 * ∑ u ∈ R i, risk w u) / J.card := by
        apply div_le_div_of_nonneg_right _ hJ.le
        exact sum_le_sum fun i _ => plant_single_failure I E h D H U hp hp' (R i) (b i) (r i) w
      _ = _ := by
        rw [← mul_sum]
        field_simp
  calc
    _ = ∑ w, μ w * ((∑ i ∈ J, loss i w) / J.card) := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun w _ => ?_
      rw [← mul_sum, mul_div_assoc]
    _ ≤ ∑ w, μ w * (3 * (n : ℝ) * ∑ u, draw u * risk w u) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpoint w) (hμ w)
    _ = 3 * (n : ℝ) * ∑ w, μ w * ∑ u, draw u * risk w u := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.incidenceDraw_total
#print axioms Erdos77Bounds.grid_single_average
