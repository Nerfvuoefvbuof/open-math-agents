import Scalar
import Degree
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FunProp

/-!
# The subcritical range at the proposed Ramsey order

A little slack above the limiting normalized clique degree is necessary.
The upper polynomial for the leaf integral can be used uniformly.
-/

namespace Erdos77Bounds
open Real Filter
open scoped Topology

noncomputable def quartic (a : ℝ) : ℝ := 1 - a/4 + a^2/18 - a^3/96 + a^4/600

noncomputable def mapRate (b ρ : ℝ) : ℝ :=
  b * ((exp 0.967 - 1 + ρ) / 0.967)

theorem quartic_margin : mapRate (exp (-0.967)) (quartic (exp (-0.967))) < 1 := by
  have ht := scalar_margin
  dsimp only at ht
  have he : exp (-0.967) * exp 0.967 = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  unfold mapRate quartic
  rw [← mul_div_assoc, div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.967), one_mul]
  apply lt_of_eq_of_lt _ ht
  conv_rhs => lhs; rw [← he]
  ring

theorem degree_slack :
    ∃ b : ℝ, 0 < b ∧ b < 0.4 ∧ mapRate b (quartic b) < 1 ∧
      ∀ᶠ k : ℕ in atTop,
        (((⌊ramseyTarget k⌋₊-2).choose (k-2) : ℕ) : ℝ) * 2 / 2^(k.choose 2) < b := by
  let a : ℝ := exp (-0.967)
  have hc : Continuous (fun t => mapRate t (quartic t)) := by
    unfold mapRate quartic
    fun_prop
  have h : ∀ᶠ b : ℝ in 𝓝[>] a, mapRate b (quartic b) < 1 :=
    (hc.continuousAt.continuousWithinAt (s := Set.Ioi a)).eventually
      (gt_mem_nhds quartic_margin)
  have h' : ∀ᶠ b : ℝ in 𝓝[>] a, b < 0.4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds scalar_interval.2)
  have h'' : ∀ᶠ b : ℝ in 𝓝[>] a, a < b := self_mem_nhdsWithin
  obtain ⟨b, hm, hb, hab⟩ := (h.and (h'.and h'')).exists
  exact ⟨b, (exp_pos _).trans hab, hb, hm, degree_eventually hab⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.degree_slack
