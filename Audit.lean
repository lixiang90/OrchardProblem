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
#print axioms Sweep.isolated_limit
#print axioms Sweep.cost_sum
#print axioms Sweep.packed
#print axioms Competitive.sparse
#print axioms slack_limit
#print axioms Sweep.lost_limit
#print axioms Sweep.horizon
#print axioms Sweep.opposite_obstruction
#print axioms Sweep.square_one
#print axioms Sweep.square_count
#print axioms Sweep.count_starts
#print axioms Sweep.edge_cost
#print axioms Sweep.prices
#print axioms Competitive.cover19
#print axioms Competitive.price
#print axioms Chords.pencil_sharp
#print axioms exterior_penalty
#print axioms diagonal_average
#print axioms chord_twenty
#print axioms reducible_count
#print axioms all_cubics
#print axioms near_irreducible
#print axioms near_reducible
#print axioms edited_coset
#print axioms one_replacement
#print axioms even_excess
#print axioms twenty_cases
#print axioms Gaps.reverse_cost
#print axioms Gaps.progress
#print axioms Gaps.half
#print axioms Gaps.coord
#print axioms Gaps.sectors
#print axioms clean_count
#print axioms ordinary_four_mul
#print axioms twenty_refined
#print axioms twenty_upper
#print axioms twenty_split
#print axioms twenty_sixteen
#print axioms twenty_centres
#print axioms Gaps.trace_of_events
#print axioms Gaps.trace_iff_search
#print axioms Gaps.sector_trace
#print axioms Gaps.clean_paths
#print axioms Gaps.prefix_limit
#print axioms Gaps.without_clean
#print axioms Gaps.short_arc
#print axioms Gaps.chart_arc
#print axioms Gaps.Strip.six
#print axioms Gaps.short_paths
#print axioms Gaps.Cert.unique
#print axioms Gaps.Cert.check_sound
#print axioms Gaps.Cert.ptest_sound
#print axioms Gaps.Cert.otest_sound
#print axioms Gaps.Cert.sound
#print axioms Gaps.Cert.catalogue_excluded
#print axioms Gaps.Cert.Fits.possible
#print axioms Gaps.catalogue_unrealizable
#print axioms Gaps.twenty_unlisted
#print axioms Sweep.joint_exit
#print axioms Sweep.joint_limit
#print axioms Competitive.nine_price
#print axioms pappus_rows
#print axioms positive_gap_obstruction
#print axioms Sweep.weighted_exit
#print axioms Sweep.ordinary_charge
#print axioms Sweep.start_limit
#print axioms Competitive.net_price
#print axioms Sweep.tangled_all
#print axioms conic_115
#print axioms point_cost
#print axioms external_cost
#print axioms big_component
#print axioms inside_cost
#print axioms refined_concentration
#print axioms Cert.Checks.realize
#print axioms Cert.witness11
#print axioms Cert.witness16
#print axioms Cert.witness19
#print axioms seven_exact
#print axioms sixteen_exact
#print axioms four_exceptions
#print axioms cutoff_twenty
#print axioms coset_extension
#print axioms smooth_bound
#print axioms least_cutoff
#print axioms possible_exception
#print axioms KyOrchard.Violates.rim_charge
#print axioms KyOrchard.RealRows.ArrangementRuns.line37
#print axioms KyOrchard.RealRows.ArrangementRuns.population101
#print axioms KyOrchard.RealRows.quote875_checks
#print axioms KyOrchard.RealRows.ArrangementRuns.reverse_price
#print axioms KyOrchard.upper_from_986
#print axioms KyOrchard.reverse_gap
#print axioms KyOrchard.upper_from_875
#print axioms KyOrchard.maximum_from_875
#print axioms Port875.line_eq
#print axioms Port875.lines_of_size_eq
#print axioms Port875.count_eq
#print axioms Port875.triples_eq
#print axioms Port875.formula_eq
#print axioms Port875.attainable_eq
#print axioms Port875.strip_bounds
#print axioms Port875.margin
#print axioms Port875.boundary
#print axioms Port875.upper
#print axioms Port875.maximum
#print axioms Depth.row_tests
#print axioms Depth.score_mono
#print axioms Depth.short_test
#print axioms Depth.cases_test
#print axioms Depth.long_test
#print axioms Depth.witness
#print axioms Depth.defect_zero
#print axioms Depth.score_sum
#print axioms Depth.Ray.stop
#print axioms Depth.clear_rays
#print axioms Depth.contact
#print axioms Depth.extents
#print axioms Depth.both_returns
#print axioms Depth.returns
#print axioms Depth.curve_bound
#print axioms Depth.high_bound
#print axioms Depth.clean_bound
#print axioms Depth.holes
#print axioms Depth.account
#print axioms Depth.reverse
#print axioms Depth.line_bound
#print axioms Depth.Cycle.inj
#print axioms Depth.Cycle.reserve
#print axioms Depth.cycle
#print axioms Depth.Cycle.limits
#print axioms Depth.gap_three
#print axioms Depth.full_score
#print axioms Depth.arm_bound
#print axioms Depth.partner_eq
#print axioms Depth.transfer_eq
#print axioms Depth.transfer_bounds
#print axioms Depth.transfer_zero
#print axioms Depth.column_eq
#print axioms Depth.column_le
#print axioms Depth.rim
#print axioms Depth.at827
#print axioms Depth.bounds
#print axioms Depth.margin
#print axioms Depth.upper
#print axioms Depth.relaxed827
#print axioms Edge.valid_rev
#print axioms Edge.traced_rev
#print axioms Edge.labelled_rev
#print axioms Edge.endpoint
#print axioms Edge.row_tests
#print axioms Edge.score_mono
#print axioms Edge.short_test
#print axioms Edge.cases_test
#print axioms Edge.long_test
#print axioms Edge.full_score
#print axioms Edge.witness
#print axioms Edge.defect_zero
#print axioms Edge.score_sum
#print axioms Edge.extents
#print axioms Edge.arm_bound
#print axioms Edge.both_returns
#print axioms Edge.returns
#print axioms Edge.curve_bound
#print axioms Edge.partner_eq
#print axioms Edge.transfer_bounds
#print axioms Edge.transfer_zero
#print axioms Edge.column_eq
#print axioms Edge.high_bound
#print axioms Edge.clean_bound
#print axioms Edge.holes
#print axioms Edge.account
#print axioms Edge.reverse
#print axioms Edge.long_support
#print axioms Edge.bootstrap
#print axioms Edge.outside
#print axioms Edge.cheap_card
#print axioms Edge.cheap_subset
#print axioms Edge.union_bound
#print axioms Edge.shared
#print axioms Edge.inside
#print axioms Edge.population101
#print axioms Edge.coarse_line
#print axioms Edge.line_bound
#print axioms Edge.bounds
#print axioms Edge.margin
#print axioms Edge.upper
#print axioms Edge.at792
#print axioms Edge.at793
#print axioms Edge.overlap793
#print axioms Edge.scaling
#print axioms Edge.relaxed793
#print axioms Outer.endpoint
#print axioms Outer.row_tests
#print axioms Outer.score_mono
#print axioms Outer.short_test
#print axioms Outer.cases_test
#print axioms Outer.long_test
#print axioms Outer.full_score
#print axioms Outer.witness
#print axioms Outer.defect_zero
#print axioms Outer.score_sum
#print axioms Outer.extents
#print axioms Outer.arm_bound
#print axioms Outer.both_returns
#print axioms Outer.returns
#print axioms Outer.curve_bound
#print axioms Outer.partner_eq
#print axioms Outer.transfer_bounds
#print axioms Outer.transfer_zero
#print axioms Outer.column_eq
#print axioms Outer.high_bound
#print axioms Outer.clean_bound
#print axioms Outer.union_price
#print axioms Outer.holes
#print axioms Outer.account
#print axioms Outer.reverse
#print axioms Outer.initial
#print axioms Outer.low
#print axioms Outer.cheap_card
#print axioms Outer.cheap_subset
#print axioms Outer.union_bound
#print axioms Outer.shared
#print axioms Outer.inside
#print axioms Outer.outside102
#print axioms Outer.population101
#print axioms Outer.line_bound
#print axioms Outer.tight
#print axioms Outer.overlap
#print axioms Outer.common
#print axioms Outer.joint
#print axioms Outer.frontier
#print axioms Outer.scaling
#print axioms Outer.bounds
#print axioms Outer.margin
#print axioms Outer.at762
#print axioms Outer.upper
#print axioms orchard_762
#print axioms orchard_763
#print axioms orchard_793
#print axioms Competitive.joint_price
#print axioms Cover1776.refined_concentration
#print axioms Cover1776.exact_maximum
#print axioms Cover1776.competitive_exact
#print axioms Cover1776.fifteen
#print axioms Cover1776.sixteen
#print axioms Cover1776.external_cover_test
#print axioms Cover1776.ReverseTest.allowance
#print axioms Cover1776.reverse_gap
#print axioms orchard
#print axioms orchard_792
#print axioms possible_sizes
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
#check Sweep.isolated_limit
#check Sweep.cost_sum
#check Sweep.packed
#check Competitive.sparse
#check slack_limit
#check Sweep.lost_limit
#check Sweep.horizon
#check Sweep.opposite_obstruction
#check Sweep.square_one
#check Sweep.square_count
#check Sweep.count_starts
#check Sweep.edge_cost
#check Sweep.prices
#check Competitive.cover19
#check Competitive.price
#check Chords.pencil_sharp
#check exterior_penalty
#check diagonal_average
#check chord_twenty
#check reducible_count
#check all_cubics
#check near_irreducible
#check near_reducible
#check edited_coset
#check one_replacement
#check even_excess
#check twenty_cases
#check Gaps.reverse_cost
#check Gaps.progress
#check Gaps.half
#check Gaps.coord
#check Gaps.sectors
#check clean_count
#check ordinary_four_mul
#check twenty_refined
#check twenty_upper
#check twenty_split
#check twenty_sixteen
#check twenty_centres
#check Gaps.trace_of_events
#check Gaps.trace_iff_search
#check Gaps.sector_trace
#check Gaps.clean_paths
#check Gaps.prefix_limit
#check Gaps.without_clean
#check Gaps.short_arc
#check Gaps.chart_arc
#check Gaps.Strip.six
#check Gaps.short_paths
#check Gaps.Cert.unique
#check Gaps.Cert.check_sound
#check Gaps.Cert.ptest_sound
#check Gaps.Cert.otest_sound
#check Gaps.Cert.sound
#check Gaps.Cert.catalogue_excluded
#check Gaps.Cert.Fits.possible
#check Gaps.catalogue_unrealizable
#check Gaps.twenty_unlisted
#check Sweep.joint_exit
#check Sweep.joint_limit
#check Competitive.nine_price
#check pappus_rows
#check positive_gap_obstruction
#check Sweep.weighted_exit
#check Sweep.ordinary_charge
#check Sweep.start_limit
#check Competitive.net_price
#check Sweep.tangled_all
#check conic_115
#check point_cost
#check external_cost
#check big_component
#check inside_cost
#check refined_concentration
#check Cert.Checks.realize
#check Cert.witness11
#check Cert.witness16
#check Cert.witness19
#check seven_exact
#check sixteen_exact
#check four_exceptions
#check cutoff_twenty
#check coset_extension
#check smooth_bound
#check least_cutoff
#check possible_exception
#check KyOrchard.Violates.rim_charge
#check KyOrchard.RealRows.ArrangementRuns.line37
#check KyOrchard.RealRows.ArrangementRuns.population101
#check KyOrchard.RealRows.quote875_checks
#check KyOrchard.RealRows.ArrangementRuns.reverse_price
#check KyOrchard.upper_from_986
#check KyOrchard.reverse_gap
#check KyOrchard.upper_from_875
#check KyOrchard.maximum_from_875
#check Port875.line_eq
#check Port875.lines_of_size_eq
#check Port875.count_eq
#check Port875.triples_eq
#check Port875.formula_eq
#check Port875.attainable_eq
#check Port875.strip_bounds
#check Port875.margin
#check Port875.boundary
#check Port875.upper
#check Port875.maximum
#check Depth.row_tests
#check Depth.score_mono
#check Depth.short_test
#check Depth.cases_test
#check Depth.long_test
#check Depth.witness
#check Depth.defect_zero
#check Depth.score_sum
#check Depth.Ray.stop
#check Depth.clear_rays
#check Depth.contact
#check Depth.extents
#check Depth.both_returns
#check Depth.returns
#check Depth.curve_bound
#check Depth.high_bound
#check Depth.clean_bound
#check Depth.holes
#check Depth.account
#check Depth.reverse
#check Depth.line_bound
#check Depth.Cycle.inj
#check Depth.Cycle.reserve
#check Depth.cycle
#check Depth.Cycle.limits
#check Depth.gap_three
#check Depth.full_score
#check Depth.arm_bound
#check Depth.partner_eq
#check Depth.transfer_eq
#check Depth.transfer_bounds
#check Depth.transfer_zero
#check Depth.column_eq
#check Depth.column_le
#check Depth.rim
#check Depth.at827
#check Depth.bounds
#check Depth.margin
#check Depth.upper
#check Depth.relaxed827
#check Edge.valid_rev
#check Edge.traced_rev
#check Edge.labelled_rev
#check Edge.endpoint
#check Edge.row_tests
#check Edge.score_mono
#check Edge.short_test
#check Edge.cases_test
#check Edge.long_test
#check Edge.full_score
#check Edge.witness
#check Edge.defect_zero
#check Edge.score_sum
#check Edge.extents
#check Edge.arm_bound
#check Edge.both_returns
#check Edge.returns
#check Edge.curve_bound
#check Edge.partner_eq
#check Edge.transfer_bounds
#check Edge.transfer_zero
#check Edge.column_eq
#check Edge.high_bound
#check Edge.clean_bound
#check Edge.holes
#check Edge.account
#check Edge.reverse
#check Edge.long_support
#check Edge.bootstrap
#check Edge.outside
#check Edge.cheap_card
#check Edge.cheap_subset
#check Edge.union_bound
#check Edge.shared
#check Edge.inside
#check Edge.population101
#check Edge.coarse_line
#check Edge.line_bound
#check Edge.bounds
#check Edge.margin
#check Edge.upper
#check Edge.at792
#check Edge.at793
#check Edge.overlap793
#check Edge.scaling
#check Edge.relaxed793
#check Outer.endpoint
#check Outer.row_tests
#check Outer.score_mono
#check Outer.short_test
#check Outer.cases_test
#check Outer.long_test
#check Outer.full_score
#check Outer.witness
#check Outer.defect_zero
#check Outer.score_sum
#check Outer.extents
#check Outer.arm_bound
#check Outer.both_returns
#check Outer.returns
#check Outer.curve_bound
#check Outer.partner_eq
#check Outer.transfer_bounds
#check Outer.transfer_zero
#check Outer.column_eq
#check Outer.high_bound
#check Outer.clean_bound
#check Outer.union_price
#check Outer.holes
#check Outer.account
#check Outer.reverse
#check Outer.initial
#check Outer.low
#check Outer.cheap_card
#check Outer.cheap_subset
#check Outer.union_bound
#check Outer.shared
#check Outer.inside
#check Outer.outside102
#check Outer.population101
#check Outer.line_bound
#check Outer.tight
#check Outer.overlap
#check Outer.common
#check Outer.joint
#check Outer.frontier
#check Outer.scaling
#check Outer.bounds
#check Outer.margin
#check Outer.at762
#check Outer.upper
#check orchard_762
#check orchard_763
#check orchard_793
#check Competitive.joint_price
#check Cover1776.refined_concentration
#check Cover1776.exact_maximum
#check Cover1776.competitive_exact
#check Cover1776.fifteen
#check Cover1776.sixteen
#check Cover1776.external_cover_test
#check Cover1776.ReverseTest.allowance
#check Cover1776.reverse_gap
#check orchard
#check orchard_792
#check possible_sizes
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
#print omitted
#print billAt
#print regularPart
#print excess
#print exceptional
#print maximumAt
#print coarseThreshold
#print n₀
#print rigidityThreshold

#eval n₀
example : (9*29+18)*29 = 8091 := by decide
example : n₀ = 762 := by decide
example : orchardNumber 762 = 96394 := by decide
example : orchardNumber 763 = 96647 := by decide
example : orchardNumber 793 = 104412 := by decide
example : (208 : ℤ)*762*761 + 3208*756 = 1812*(90*756-288) + 274080 := by decide
example : (208 : ℤ)*763*762 + 3208*759 = 1812*(90*759-288) + 111456 := by decide
example : Outer.outgoing 24 = 60 ∧ Outer.outgoing 45 = 1170 ∧
    Outer.incoming .last .first 45 2 3 5 0 = 1604 ∧
    Outer.incoming .last .first 46 2 3 5 1 = 1713 := by decide +kernel
example : orchardNumber 792 = 104149 := by decide
example : orchardNumber 794 = 104676 := by decide
example : (16 : ℤ)*792*791 + 258*786 = 145*(90*786-288) + 10800 := by decide
example : (16 : ℤ)*794*793 + 258*790 = 145*(90*790-288) + 10352 := by decide
example : Edge.outgoing 29 = 58 ∧ Edge.outgoing 46 = 184 ∧
    Edge.incoming .last .first 46 2 3 5 = 242 := by decide +kernel

/- Endpoints of the preceding four-step estimate. -/
example : orchardNumber 798 = 105736 := by decide
example : (8 : ℤ)*798*797 + 130*792 = 73*(90*792-288) + 8592 := by decide
example : (8 : ℤ)*799*798 + 130*795 = 73*(90*795-288) + 2040 := by decide

/- Historical checks for the interior-only certificate. -/
example : orchardNumber 828 = 113851 := by decide
example : (224 : ℤ)*828*827 + 3792*822 = 2120*(90*822-288) + 275328 := by decide

/- The two tight rows of the certificate. Uniformly scaling the scores
   and changing the base K cannot by itself close the gap at 827. -/
example : Depth.outgoing 37 = 840 ∧ Depth.outgoing 46 = 1056 ∧
    Depth.incoming .first .last 46 2 4 4 = 1512 ∧
    Depth.incoming .first .last 46 2 3 5 = 1512 := by decide +kernel
example (K z C : ℤ) (hK : 0 ≤ K)
    (h37 : 74*(K+12*z) ≤ C + 840*z)
    (h46 : 92*(K+12*z) + 1512*z ≤ C + 1056*z + 48*42*z) :
    530*K ≤ 7*C ∧ 8*K*827*826 + 2*(C-8*K)*823 ≤ C*73782 := by
  constructor <;> linarith

example : orchardNumber 875 = 127167 := by decide
example : rigidityThreshold = 1776 := by decide
example : orchardNumber 11 = 15 := by decide
example : orchardNumber 16 = 35 := by decide
example : orchardNumber 19 = 51 := by decide
example : orchardNumber 20 = 57 := by decide
example : orchardNumber 7 = 5 := by decide
example : orchardNumber 9 = 10 := by decide
example : orchardNumber 14 = 26 := by decide
