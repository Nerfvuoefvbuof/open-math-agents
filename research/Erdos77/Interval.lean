import Bounds
import Lower

/-!
# The interval for Erdős problem 77

Both extremal limits refer to the exact sequence in the problem.
The conclusion leaves a strict numerical gap between the two bounds.
-/

open SimpleGraph Filter Real
open scoped Topology

namespace Erdos77Bounds

theorem interval :
    let u := fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    sqrt 2 ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧
      limsup u atTop ≤ exp 1.13516216 ∧ exp 1.13516216 < 3.1116781 := by
  intro u
  have hu : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨_, (above_rate rate_lt).mono fun _ hk => hk.2⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨sqrt 2, (eventually_ge_atTop 5).mono fun _ hk => (root_lower hk).le⟩
  refine ⟨lower_limit, liminf_le_limsup hu hl, upper_limit, ?_⟩
  exact rate_lt.trans_eq (by norm_num)

theorem any_limit {L : ℝ}
    (h : Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 L)) :
    sqrt 2 ≤ L ∧ L < 3.1116781 := by
  exact ⟨possible_answer_lower h, ((possible_answer h).trans_lt rate_lt).trans_eq (by norm_num)⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.interval
#print axioms Erdos77Bounds.any_limit

