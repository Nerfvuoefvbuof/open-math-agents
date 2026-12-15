import Pointed

/-!
# Transferring a labelled charge to the space of embedded trees

At each outcome a chosen witness can be labelled by every permutation.
The resulting placements are distinct, even if some of the parent maps
are equal. This permits summation over ordinary placements.
-/

open Finset Classical
namespace Erdos77Bounds
noncomputable section

variable {Ω X : Type*} [Fintype Ω] {s : ℕ}

theorem labelled_transfer (loss : Ω → ℝ) (μ : Ω → ℝ)
    (B : Pointing s → X → Ω → Prop) (allowed : Pointing s → Finset X)
    (hl : ∀ w, 0 ≤ loss w) (hm : ∀ w, loss w ≤ μ w) (hs : 0 < s)
    (encode : ∀ w, 0 < loss w →
      ∃ (c : Equiv.Perm (Fin s) → Pointing s) (a : Equiv.Perm (Fin s) → X),
        Function.Injective a ∧ ∀ e, a e ∈ allowed (c e) ∧ B (c e) (a e) w) :
    ∃ code : Ω → Equiv.Perm (Fin s) → Pointing s, ∀ f,
      labelledMass loss code f ≤ ∑ x ∈ allowed f, ∑ w, if B f x w then μ w else 0 := by
  let d : Fin s := ⟨0,hs⟩
  let code (w : Ω) : Equiv.Perm (Fin s) → Pointing s :=
    if h : 0 < loss w then (encode w h).choose else fun _ => (d,d,fun _ => d)
  refine ⟨code,fun f => ?_⟩
  unfold labelledMass
  simp only [sum_filter]
  rw [sum_comm, sum_comm (s := allowed f)]
  apply sum_le_sum
  intro w _
  have hn (x : X) (_ : x ∈ allowed f) : 0 ≤ if B f x w then μ w else 0 := by
    split
    · exact (hl w).trans (hm w)
    · exact le_rfl
  by_cases h : 0 < loss w
  · obtain ⟨a,hinj,hgood⟩ := (encode w h).choose_spec
    rw [← sum_filter]
    let U := univ.filter fun e => code w e = f
    have he (e : Equiv.Perm (Fin s)) (he : e ∈ U) : a e ∈ allowed f ∧ B f (a e) w := by
      have hf : (encode w h).choose e = f := by
        simpa only [code, dif_pos h] using (mem_filter.mp he).2
      rw [← hf]
      exact hgood e
    have hsub : U.image a ⊆ allowed f := by
      intro x hx
      obtain ⟨e,he',rfl⟩ := mem_image.mp hx
      exact (he e he').1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hn x hx))
    rw [sum_image hinj.injOn]
    apply sum_le_sum
    intro e he'
    rw [if_pos (he e he').2]
    exact hm w
  · have he : loss w = 0 := le_antisymm (not_lt.mp h) (hl w)
    simp only [he,ite_self,sum_const_zero]
    exact sum_nonneg hn

end
end Erdos77Bounds

#print axioms Erdos77Bounds.labelled_transfer
