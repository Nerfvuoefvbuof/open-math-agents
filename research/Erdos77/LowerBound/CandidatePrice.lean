import GridSinglePrice
import Distortion

/-!
# Single-hit and total distortion for candidates at one leaf

The label x is deleted from every candidate block. Any remaining
coordinate therefore shares a clique with the distinct variable x,
so the codegree gives its incidence bound. Membership of the label in
the witness follows from the candidate definition whenever needed.
-/

namespace Erdos77Bounds
open Finset Real Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] {M : ℕ} {p : ℝ}

theorem candidate_incidence (I : Finset ι) (E : ι → Finset V) (S P : Finset V)
    {c : ℕ} (hco : ∀ x y, x ≠ y → (I.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ c)
    (x u : V) :
    ((leafCandidates (allowedCliques I E S) E P x).filter fun i => u ∈ (E i).erase x).card ≤ c := by
  by_cases he : u = x
  · subst u
    simp
  refine (card_le_card ?_).trans (hco x u (Ne.symm he))
  intro i hi
  obtain ⟨hi,hu⟩ := mem_filter.mp hi
  obtain ⟨hia,hinter⟩ := mem_filter.mp hi
  have hix := (mem_inter.mp (eq_singleton_iff_unique_mem.mp hinter).1).1
  exact mem_filter.mpr ⟨(mem_filter.mp hia).1,hix,(mem_erase.mp hu).2⟩

variable [Fintype V] (I : Finset ι) (E : ι → Finset V) (h D H m c : ℕ)
    (S P : Finset V) (x : V) (b : Bool) (r : Fin M)
    (hp : 0 < p) (hp' : p ≤ 1/3)
    (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H) (he : ∀ i ∈ I, (E i).card = m)
    (hs : ∀ T ⊆ S \ P, stableOn (exp (2 / (m : ℝ)^2)) (gridGuardedMass I E p h D H M) T)
    (μ : Grid V M → ℝ) (hμ : ∀ w, 0 ≤ μ w) (htotal : ∑ w, μ w = 1)
    (hchange : ∀ w, μ w ≤ exp H / gridGuardedMass I E p h D H M (S \ P) *
      (if gridSurvives I E h D H (S \ P) w then gridMass p w else 0))
    (hco : ∀ x y, x ≠ y → (I.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ c)
    (hm20 : 20 ≤ m) (hHm : H ≤ m) (hc16 : (c : ℝ) * (m : ℝ)^16 ≤ 2^(m-1))

include hp hp' h₂ hH he hs hμ htotal hchange hco hm20 hHm hc16

theorem candidate_single_price :
    let J := leafCandidates (allowedCliques I E S) E P x
    (2 : ℝ)^(m-1) / (m : ℝ)^2 < J.card →
    (∑ i ∈ J, ∑ w, μ w * gridSingleMass I E p h D H (S \ P) ((E i).erase x) b r w)
      / J.card ≤ 15 / (m : ℝ) := by
  intro J hj
  have hR (i : ι) (hi : i ∈ J) : ((E i).erase x).card = m-1 := by
    obtain ⟨hia,hinter⟩ := mem_filter.mp hi
    have hix := (mem_inter.mp (eq_singleton_iff_unique_mem.mp hinter).1).1
    rw [card_erase_of_mem hix, he i (mem_filter.mp hia).1]
  exact grid_single_price I E h D H m (S \ P) hp hp' (Nat.zero_lt_of_lt r.isLt)
    h₂ hH (fun i hi => (he i hi).le) hs μ hμ htotal hchange
    J (fun i => (E i).erase x) (fun _ => b) (fun _ => r) c hR
    (fun u => Nat.cast_le.mpr (candidate_incidence I E S P hco x u)) hm20 hHm hj hc16

theorem candidate_mass_bound :
    let J := leafCandidates (allowedCliques I E S) E P x
    (2 : ℝ)^(m-1) / (m : ℝ)^2 < J.card →
    ∀ g : ↥J → ℝ, (∀ i : ↥J, g i ≤
      (∑ w, μ w * gridSingleMass I E p h D H (S \ P) ((E i).erase x) b r w) + 5 / (m : ℝ)) →
    (∑ i : ↥J, g i) / J.card ≤ 20 / (m : ℝ) := by
  intro J hj g hg
  have hm : 0 < m := by omega
  have hj0 : 0 < (J.card : ℝ) := lt_trans (by positivity) hj
  have hj' : J.Nonempty := card_pos.mp (by exact_mod_cast hj0)
  exact distortion_average g
    (fun i => ∑ w, μ w * gridSingleMass I E p h D H (S \ P) ((E i).erase x) b r w)
    hj' hg (candidate_single_price I E h D H m c S P x b r hp hp' h₂ hH he hs
      μ hμ htotal hchange hco hm20 hHm hc16 hj)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.candidate_single_price
#print axioms Erdos77Bounds.candidate_mass_bound
