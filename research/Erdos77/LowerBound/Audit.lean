import VerifiedLower
import Proposed
import CanonicalLoss
import Priority
import ProductBlock
import Planting
import Ranks

/-!
# Audit of the lower-bound development

Print the exact statement, the classical Ramsey definitions and the
dependencies of both the final theorem and the intermediate estimates.
The checked example also writes the constant as an exact fraction and
uses the definition with two complete graphs.
-/

open Erdos77Bounds
#check verified_lower
#print verified_lower
#print SimpleGraph.diagonalRamsey
#print SimpleGraph.classicalRamsey
#print SimpleGraph.graphRamsey
#print axioms verified_lower
#check suppression_verified
#print axioms suppression_verified
#check rare_verified
#print axioms rare_verified
#print axioms FamilyBound.average
#print axioms lossEstimate_of_average
#print axioms suppressed_of_loss
#print axioms Geometry.grid_limit
#print axioms placement_of_suppression
#print axioms pointed_of_placement
#print axioms FamilyBound.risk
#print axioms grid_single_price
#print axioms family_cutoffs
#print axioms grid_danger_bound
#print axioms Geometry.strict_bound
#print axioms gridCharge_strict_tendsto
#print axioms bad_transition

open SimpleGraph Filter Real in
example :
    ∀ᶠ k : ℕ in atTop,
      √2 / exp 1 * (√2)^k * ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2967 / 1000) <
      (graphRamsey (completeGraph (Fin k)) (completeGraph (Fin k)) : ℝ) := by
  rw [show (2967 : ℝ) / 1000 = 2.967 by norm_num]
  exact verified_lower

#check factorial_lower
#check linear_lower
#check proposed_lower
#print massInputs
#print rareEstimate
#print pointedEstimate
#print axioms factorial_lower
#print axioms linear_lower
#print axioms proposed_lower
#print axioms pointed_of_canonical
#print axioms traceAt.canonical
#print axioms priorityWins_probability
#print axioms gridRanks_uniform
#print axioms SupportedEvents.product_block_log
#print axioms planting_thinning
#print axioms eventually_target_overlap
#print axioms weighted_parent_maps_le
#print axioms weight_average_le_g
