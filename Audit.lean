import Orchard

/- This file intentionally prints hypotheses as well as the kernel's
   axiom dependencies. A theorem parameter is not an axiom. -/
open Orchard

#print axioms sylvester_gallai
#print axioms pair_count
#print axioms Seven.counterexample
#print axioms cutoff_lower
#print axioms missing_matching
#print axioms triple_identity
#print axioms near_cubic
#print axioms Chords.closed_counts
#print axioms attain
#print axioms PencilPoly.six
#print axioms at_most_one_singular
#print axioms Coordinates.torsion
#print axioms finite_chart
#print axioms GroupChart.sg_limit
#print axioms GroupChart.torsion
#print axioms real_cubic_facts
#print axioms polygon_facts
#print axioms cubic_ordinary
#print axioms polygon_ordinary
#print axioms theorem_1_2
#print axioms View.count
#print axioms dirac_attain
#print axioms dirac_motzkin
#print axioms common_odd
#print axioms real_flex
#print axioms WS.normal_form
#print axioms cubic_law
#print axioms cubic_facts
#print axioms cubic_intersection
#print axioms Interp.conic_factor
#print axioms Interp.chasles
#print axioms Rotation.State.step
#print axioms Sweep.triangle
#print axioms Sweep.unsafe_count
#print axioms star_cover
#print axioms StarCover.large_cubic
#print axioms StarCover.large_conic
#print axioms intermediate
#print axioms proposition_5_3_weak
#print axioms Rotation.State.advance
#print axioms Sweep.loss_estimate
#print axioms Competitive.budget
#print axioms Competitive.open_bound
#print axioms Competitive.rough_flags
#print axioms Sweep.boundary_limit
#print axioms Competitive.cover
#print axioms removed_limit
#print axioms dominant_component
#print axioms conic_bounds
#print axioms small_conic
#print axioms concentrated
#print axioms through_double
#print axioms rigidity
#print axioms extremal_near
#print axioms Competitive.exact
#print axioms competitive_exact
#print axioms orchard
#print axioms theorem_1_3
#print axioms orchard_exact
#print axioms orchard_real
#print axioms orchard_max
#print axioms extremal_coset
#print axioms coset_equality
#print axioms extremal_iff
#print axioms Param.shift_nine
#print axioms Param.shift_twelve
#print axioms theorem_1_4
#print axioms model_bound
#print axioms corollary_1_6

#print axioms model_orchard
#print axioms orchard_of_full
#print axioms main_results

#check sylvester_gallai
#check dirac_attain
#check View.count
#check model_orchard
#check main_results
#check attain
#check cutoff_lower
#check dirac_motzkin
#check real_flex
#check cubic_law
#check cubic_facts
#check cubic_intersection
#check star_cover
#check intermediate
#check proposition_5_3_weak
#check Rotation.State.advance
#check Sweep.loss_estimate
#check Competitive.budget
#check Competitive.open_bound
#check Competitive.rough_flags
#check Sweep.boundary_limit
#check Competitive.cover
#check removed_limit
#check dominant_component
#check conic_bounds
#check small_conic
#check concentrated
#check through_double
#check rigidity
#check extremal_near
#check Competitive.exact
#check competitive_exact
#check orchard
#check theorem_1_3
#check orchard_exact
#check orchard_real
#check orchard_max
#check extremal_coset
#check extremal_iff
#check Param.shift_nine
#check Param.shift_twelve
#check theorem_1_4
#check model_bound
#check corollary_1_6
#print N
#print rich
#print spanned
#print joinPair
#print onLine
#print StarCover
#print CoversAt
#print IntermediateStructure
#print AlmostCubic
#print LineCover
#print CubicForm.irred
#print CubicLaw
#print GroupChart
#print View
#print FullStructure
#print Model
#print CosetModel
#print WeakStructure
#print SlowStructure
#print OrchardFrom
#print Competitive
#print CoverBudget
#print coarseThreshold
#print n₀

#eval n₀
example : n₀ = (9*50+18)*50 := by decide
example : n₀ = 23400 := by decide
example : orchardNumber 7 = 5 := by decide
example : orchardNumber 9 = 10 := by decide
example : orchardNumber 14 = 26 := by decide
