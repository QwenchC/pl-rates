import PL01
import Family.Global
import Family.Digits
import Family.Rounded
import Family.Obstruction
import Family.FirstOrder
import Family.Classify
import Family.Quad
import Family.Scalar
import Family.SuperBand
import Family.PGPlateauGap
import Family.PGManyBound
import Family.Selection
import Family.IPMerge
import Family.IPCaps
import Family.IPUnit
import Family.IPQuarter
import Family.OLimit
import Family.IBalance
import Family.AProject
import Family.RStrict
import Family.RRobust
import Family.XStrong
import Family.DDigits
import Family.WEnd
import Family.YView

/-! Curvature-dependent statements and combined public proof audit. -/
#check PL01.Family.worst_case
#check PL01.Family.global_upper
#check PL01.Family.global_sharp
#check PL01.Family.best_global
#check PL01.Family.optimal_N
#check PL01.Family.bestStep_mem
#check PL01.Family.star_characterization
#check PL01.Family.strict_gap
#check PL01.Family.gap_other
#check PL01.Family.gap_iff
#check PL01.Family.convex_equiv
#check PL01.Family.convex_root_unique
#check PL01.Family.convex_optimum_exists
#check PL01.Family.convex_best
#check PL01.Family.exact_rate
#check PL01.Family.normalized_rate
#check PL01.Family.Pattern.exact_rate
#check PL01.Family.Trace.objective_pl
#check PL01.Family.Trace.objective_lower
#check PL01.Family.Pattern.step_bound
#check PL01.Family.root_unique
#check PL01.Family.solve_critical
#check PL01.Family.solve_low
#check PL01.Family.S_pos
#check PL01.Family.critical_limit
#check PL01.Family.Check.convex_test
#check PL01.Family.Check.convex_best_digits
#check PL01.Family.Check.convex_breaks
#check PL01.Family.Check.positive_best_digits
#check PL01.Family.Check.nonmonotone
#check PL01.Family.line_infimum
#check PL01.Family.line_one
#check PL01.Family.line_upper
#check PL01.Family.global_saddle
#check PL01.Family.saddle
#check PL01.Family.convex_line_worst
#check PL01.Family.global_line_sharp
#check PL01.Family.convex_line_sharp
#check PL01.Family.Pattern.strict_support
#check PL01.Family.Pattern.last_strong
#check PL01.Family.restart_gain
#check PL01.Family.compare_constant
#check PL01.Family.PairBound.repeat
#check PL01.Family.PairBound.odd
#check PL01.Family.Param.momentum
#check PL01.Family.Param.correlation
#check PL01.Family.Param.transport
#check PL01.Family.Pattern.stability
#check PL01.Family.exists_angle
#check PL01.Family.Barrier.distance_penalty
#check PL01.Family.full_path
#check PL01.Family.Pattern.sharing
#check PL01.Family.Param.shares
#check PL01.Family.Shares.first
#check PL01.Family.Shares.last
#check PL01.Family.Triple.psd
#check PL01.Family.Coeff.certified
#check PL01.Family.Coeff.opt
#check PL01.Family.unrestricted_best
#check PL01.Family.unrestricted
#check PL01.Family.Check.general_pair
#check PL01.Family.Check.general_gain
#check PL01.Family.Check.convex_pair
#check PL01.Family.Check.convex_gain
#check PL01.Family.Remote.slope_lip
#check PL01.Family.Remote.Motion.local_model
#check PL01.Family.Remote.Layout.pasted
#check PL01.Family.Remote.Tilt.outgoing
#check PL01.Family.Remote.avoid
#check PL01.Family.Remote.seed_to_orbit
#check PL01.Family.Remote.improve_param
#check PL01.Family.Remote.normalized_realizes
#check PL01.Family.Remote.many_steps
#check PL01.Family.exact_line
#check PL01.Family.Barrier.retained_distance
#check PL01.Family.full_cones
#check PL01.Family.Tight.orthogonal
#check PL01.Family.Tight.active
#check PL01.Family.Tight.gradient_energy
#check PL01.Family.Tight.sweep
#check PL01.Family.Tight.face
#check PL01.Family.Tight.rigidity
#check PL01.Family.Tight.projected
#check PL01.Family.strict_two
#check PL01.Family.strict_line
#check PL01.Family.line_not_attained
#check PL01.Family.general_line_supremum
#check PL01.Family.Ultra.limit_PL
#check PL01.Family.Ultra.limit_gradient
#check PL01.Family.Ultra.Point.val_tendsto
#check PL01.Family.Ultra.compact_observations
#check PL01.Family.Ultra.Point.attain
#check PL01.Family.Ultra.Point.common_derivative
#check PL01.Family.Ultra.ratios_eq
#check PL01.Family.Ultra.opt_worst
#check PL01.Family.Ultra.Hit.overlap_eq
#check PL01.Family.Ultra.max_terminal
#check PL01.Family.Ultra.sensitivity
#check PL01.Family.Ultra.pair_max
#check PL01.Family.Ultra.pair_slope
#check PL01.Family.Peak.active
#check PL01.Family.Peak.stationary
#check PL01.Family.Peak.gradient_energy
#check PL01.Family.Peak.same
#check PL01.Family.Peak.termination
#check PL01.Family.Peak.sweep
#check PL01.Family.Peak.face
#check PL01.Family.Peak.rigidity
#check PL01.Family.Barrier.translated_distance
#check PL01.Family.Pattern.saturated_scale
#check PL01.Family.short_hit
#check PL01.Family.small_hit
#check PL01.Family.elementary_strict
#check PL01.Family.large_hit
#check PL01.Family.Schedule.equal_iff
#check PL01.Family.Schedule.tight_energy
#check PL01.Family.Schedule.greatest
#check PL01.Family.Schedule.necessary
#check PL01.Family.Schedule.strict
#check PL01.Family.Schedule.distinct
#check PL01.Family.Schedule.Patch.extend
#check PL01.Family.Schedule.directions
#check PL01.Family.Schedule.sector_inside
#check PL01.Family.Schedule.Segment.join
#check PL01.Family.Schedule.Knot.straight
#check PL01.Family.Schedule.bend
#check PL01.Family.Schedule.advance
#check PL01.Family.Schedule.short_sharp
#check PL01.Family.Schedule.classification
#check PL01.Family.Schedule.product_iff
#check PL01.Family.PG.Split.Update.sub
#check PL01.Family.PG.Split.Update.of_sub
#check PL01.Family.PG.Tilt.data
#check PL01.Family.PG.Tilt.min_zero
#check PL01.Family.PG.Tilt.update
#check PL01.Family.PG.Tilt.strict
#check PL01.Family.PG.example_ratio
#check PL01.Family.PG.crossing_exists
#check PL01.Family.PG.Crossing.unique
#check PL01.Family.PG.Crossing.gap
#check PL01.Family.PG.family_gap
#check PL01.Family.PG.Quad.bound
#check PL01.Family.PG.Crossing.quadratic
#check PL01.Family.PG.Split.Data.minimizer
#check PL01.Family.PG.Split.Data.envelope
#check PL01.Family.PG.Sector.separate
#check PL01.Family.PG.Sector.first
#check PL01.Family.PG.Sector.last
#check PL01.Family.PG.Split.Update.first_band
#check PL01.Family.PG.Split.Update.noPL
#check PL01.Family.PG.Split.Update.last_band
#check PL01.Family.PG.first_sharp
#check PL01.Family.PG.last_sharp
#check PL01.Family.PG.SharpBand.iterate
#check PL01.Family.PG.Sector.balanced
#check PL01.Family.PG.Split.Update.balanced_bound
#check PL01.Family.PG.Split.Update.unit_middle
#check PL01.Family.PG.Split.Data.growth_step
#check PL01.Family.PG.Split.Data.growth
#check PL01.Family.PG.Split.Data.unique
#check PL01.Family.PG.Split.Update.largePL
#check PL01.Family.PG.super_sharp
#check PL01.Family.PG.short_exact
#check PL01.Family.PG.unit_exact
#check PL01.Family.PG.Plateau.data
#check PL01.Family.PG.Plateau.update
#check PL01.Family.PG.plateau_exists
#check PL01.Family.PG.plateau_rational
#check PL01.Family.PG.Quad.harmonic
#check PL01.Family.PG.Quad.weight_bound
#check PL01.Family.PG.Quad.bound_super
#check PL01.Family.PG.Quad.convex_exact
#check PL01.Family.PG.RankOne.data
#check PL01.Family.PG.RankOne.model
#check PL01.Family.PG.Quad.long
#check PL01.Family.PG.plateau_gap
#check PL01.Family.PG.Many.Chart.psd
#check PL01.Family.PG.Many.Chart.cost
#check PL01.Family.PG.Many.Chart.square
#check PL01.Family.PG.Many.Chart.nonneg
#check PL01.Family.PG.Sector.dual_mixed
#check PL01.Family.PG.Many.Chart.distance
#check PL01.Family.PG.Many.two_steps
#check PL01.Family.Tight.scaled_gap
#check PL01.Family.Tight.nearest
#check PL01.Family.Choice.criterion
#check PL01.Family.Choice.strict
#check PL01.Family.Choice.second
#check PL01.Family.Tight.pastCap
#check PL01.Family.Tight.future
#check PL01.Family.Tight.escape
#check PL01.Family.near_chain
#check PL01.Family.Choice.Bow.parabola
#check PL01.Family.Choice.bBend
#check PL01.Family.Choice.B_alt
#check PL01.Family.Choice.B_lt
#check PL01.Family.Choice.pastXY
#check PL01.Family.Choice.pastScore
#check PL01.Family.Choice.pastStrict
#check PL01.Family.Choice.generators
#check PL01.Family.Choice.envelopeSupport
#check PL01.Family.Choice.unique
#check PL01.Family.Choice.lineUnique
#check PL01.Family.choice_sharp
#check PL01.Family.nearest_strict
#check PL01.Family.selectable_sharp
#check PL01.Family.nearest_supremum
#check PL01.Family.nearest_iff
#check PL01.Family.unique_iff
#check PL01.Family.selection
#check PL01.Family.Interp.energy_half
#check PL01.Family.Interp.force
#check PL01.Family.Interp.necessary
#check PL01.Family.Interp.attain
#check PL01.Family.Interp.Rules.global_pl
#check PL01.Family.Interp.Rules.reproduce
#check PL01.Family.Interp.interpolation
#check PL01.Family.Interp.given_parameters
#check PL01.Family.Interp.tree_equiv
#check PL01.Family.Interp.level_finite
#check PL01.Family.Interp.Window.bounded
#check PL01.Family.Interp.fixed_dimension
#check PL01.Family.Interp.Tower.all_windows
#check PL01.Family.Interp.arbitrary_dimension
#check PL01.Family.Interp.Next.merge
#check PL01.Family.Interp.Sprouts.complete
#check PL01.Family.Interp.Walks.sufficient
#check PL01.Family.Interp.weak_limit
#check PL01.Family.Interp.rough_limit
#check PL01.Family.Interp.travel_step
#check PL01.Family.Interp.Descent.cut_travel
#check PL01.Family.Interp.Rules.rough
#check PL01.Family.Interp.walks_iff
#check PL01.Family.Interp.mesh_iff
#check PL01.Family.Interp.graded
#check PL01.Family.Interp.graded_iff
#check PL01.Family.Interp.bernstein
#check PL01.Family.Interp.InnerGrid.walks
#check PL01.Family.Interp.InnerGrid.sufficient
#check PL01.Family.Interp.Grid.inner
#check PL01.Family.Interp.Bend.reference
#check PL01.Family.Interp.Table.scalar_choice
#check PL01.Family.Interp.Table.Matches.combine
#check PL01.Family.Interp.Table.bounds
#check PL01.Family.Interp.Table.sandwich
#check PL01.Family.Interp.Arity.clash
#check PL01.Family.Interp.Arity.Frame.impossible
#check PL01.Family.Interp.Arity.missing
#check PL01.Family.Interp.Arity.arbitrary_arity
#check PL01.Family.Interp.UnitCase.Valid.eqs
#check PL01.Family.Interp.UnitCase.Valid.ray
#check PL01.Family.Interp.UnitCase.Valid.normal
#check PL01.Family.Interp.UnitCase.Valid.zero_set
#check PL01.Family.Interp.UnitCase.Valid.convex
#check PL01.Family.Interp.UnitCase.Valid.projection
#check PL01.Family.Interp.walls_of_unit
#check PL01.Family.Interp.Walls.interpolant
#check PL01.Family.Interp.unit_interpolation
#check PL01.Family.Interp.PairTest.refine_cells
#check PL01.Family.Interp.PairTest.extremal
#check PL01.Family.Interp.PairTest.Axes.cap
#check PL01.Family.Interp.PairTest.velocity
#check PL01.Family.Interp.PairTest.turn_exists
#check PL01.Family.Interp.PairTest.Turn.min
#check PL01.Family.Interp.PairTest.both
#check PL01.Family.Interp.PairTest.normalized
#check PL01.Family.Interp.PairTest.arc_gap
#check PL01.Family.Interp.PairTest.closest
#check PL01.Family.Interp.PairTest.criterion
#check PL01.Family.Interp.PairTest.closed_int
#check PL01.Family.Interp.PairTest.check_iff
#check PL01.Family.Interp.PairTest.closed_test
#check PL01.Family.Interp.PairTest.threshold
#check PL01.Family.Interp.PairTest.separates
#check PL01.Family.Oracle.Level.hides
#check PL01.Family.Oracle.Axis.preserve
#check PL01.Family.Oracle.Bundle.global_pl
#check PL01.Family.Oracle.Bundle.last
#check PL01.Family.Oracle.Segment.velocity
#check PL01.Family.Oracle.Axis.peak
#check PL01.Family.Oracle.Segment.extend
#check PL01.Family.Oracle.Patch.identical
#check PL01.Family.Oracle.Regime.unique
#check PL01.Family.Oracle.Rate.patch
#check PL01.Family.Oracle.final_patch
#check PL01.Family.Oracle.track
#check PL01.Family.Oracle.instance_for
#check PL01.Family.Oracle.lower
#check PL01.Family.Oracle.gd_guarantee
#check PL01.Family.Oracle.adaptive
#check PL01.Family.Oracle.from_origin
#check PL01.Family.Oracle.between
#check PL01.Family.Oracle.uniform_bounds
#check PL01.Family.Oracle.cubic
#check PL01.Family.Oracle.Ill.Cell.bundle
#check PL01.Family.Oracle.Ill.added
#check PL01.Family.Oracle.Ill.Stage.pinned
#check PL01.Family.Oracle.Ill.Stage.same
#check PL01.Family.Oracle.Ill.first_axis
#check PL01.Family.Oracle.Ill.next_axis
#check PL01.Family.Oracle.Ill.Trace.result
#check PL01.Family.Oracle.Ill.box_lower
#check PL01.Family.Oracle.Ill.adversary
#check PL01.Family.Oracle.Ill.anchored
#check PL01.Family.Oracle.Ill.linear_lower
#check PL01.Family.Oracle.Ill.proximal
#check PL01.Family.Oracle.Ill.Fence.cap
#check PL01.Family.Oracle.Ill.Bound.step
#check PL01.Family.Oracle.Ill.Bound.finish
#check PL01.Family.Oracle.Ill.invariant
#check PL01.Family.Oracle.Ill.final_fence
#check PL01.Family.Oracle.Ill.guarantee
#check PL01.Family.Oracle.Ill.method
#check PL01.Family.Oracle.Ill.sandwich
#check PL01.Family.Oracle.Ill.expansion
#check PL01.Family.Interp.Arcs.Law.choose_peak
#check PL01.Family.Interp.Arcs.Peak.gap
#check PL01.Family.Interp.Arcs.Law.pieces
#check PL01.Family.Interp.Arcs.Traced.grid
#check PL01.Family.Interp.Arcs.unit_strict
#check PL01.Family.Interp.Arcs.minimize
#check PL01.Family.Interp.Arcs.Best.kkt
#check PL01.Family.Interp.Arcs.finite_net
#check PL01.Family.Interp.Arcs.continuous_net
#check PL01.Family.Interp.Arcs.Net.no_jump
#check PL01.Family.Interp.Arcs.Net.law
#check PL01.Family.Interp.Arcs.Net.derivative
#check PL01.Family.Interp.Arcs.span_deriv
#check PL01.Family.Interp.Arcs.Net.segment
#check PL01.Family.Interp.Arcs.Net.finite
#check PL01.Family.Interp.Arcs.single_limit
#check PL01.Family.Interp.Arcs.route_limit
#check PL01.Family.Interp.Arcs.necessity
#check PL01.Family.Interp.Arcs.Formula.sufficient
#check PL01.Family.Interp.Arcs.formula_iff
#check PL01.Family.Interp.Arcs.Checks.iff
#check PL01.Family.Interp.Arcs.audit_iff
#check PL01.Family.Interp.Arcs.tree_iff
#check PL01.Family.Interp.Arcs.reduced_test
#check PL01.Family.Interp.Arcs.forward
#check PL01.Family.Interp.Arcs.backward
#check PL01.Family.Interp.finite_interpolation
#check PL01.Family.Coin.place
#check PL01.Family.Coin.Reply.realize
#check PL01.Family.Coin.Sheet.reply
#check PL01.Family.Coin.Small.plan
#check PL01.Family.Coin.deterministic
#check PL01.Family.Coin.dimension_six
#check PL01.Family.Coin.Scheme.Short.prices
#check PL01.Family.Coin.Prices.balance
#check PL01.Family.Coin.variance
#check PL01.Family.Coin.Round.path_cost
#check PL01.Family.Coin.Round.decrease
#check PL01.Family.Coin.Model.slide
#check PL01.Family.Coin.Round.price
#check PL01.Family.Coin.Round.expected
#check PL01.Family.Coin.lottery
#check PL01.Family.Coin.unit_lower
#check PL01.Family.Coin.Range.upper
#check PL01.Family.Coin.Range.lower
#check PL01.Family.Coin.separation
#check PL01.Family.Coin.valid
#check PL01.Family.Coin.Model.coco
#check PL01.Family.Coin.row_output
#check PL01.Family.Coin.Perturbed.close
#check PL01.Family.Coin.Perturbed.loss
#check PL01.Family.Coin.Perturbed.rounded
#check PL01.Family.Coin.Read.early
#check PL01.Family.Coin.Range.robust
#check PL01.Family.Coin.Range.robust_lower
#check PL01.Family.Coin.robust_separation
#check PL01.Family.Relative.raised_pl
#check PL01.Family.Relative.raised_strong
#check PL01.Family.Relative.center_exists
#check PL01.Family.Relative.Center.back_pl
#check PL01.Family.Relative.Center.lower_support
#check PL01.Family.Relative.equal_path
#check PL01.Family.Relative.price_bound
#check PL01.Family.Relative.price_hit
#check PL01.Family.Relative.price_mono
#check PL01.Family.Relative.price_ratio
#check PL01.Family.Relative.price_cont
#check PL01.Family.Relative.weighted_ivt
#check PL01.Family.Relative.invert
#check PL01.Family.Relative.step_iff
#check PL01.Family.Relative.price_upper
#check PL01.Family.Relative.price_hits
#check PL01.Family.Relative.lag_spec
#check PL01.Family.Relative.sharp
#check PL01.Family.Relative.price_eq
#check PL01.Family.Relative.contracts
#check PL01.Family.Relative.global_upper
#check PL01.Family.Relative.global_sharp
#check PL01.Family.Relative.worst_case
#check PL01.Family.Relative.boundary_high
#check PL01.Family.Relative.boundary_low
#check PL01.Family.Relative.negative
#check PL01.Family.Relative.uncontrolled
#check PL01.Family.Relative.small_eq
#check PL01.Family.Relative.strong_all
#check PL01.Family.Relative.strict_iff
#check PL01.Family.Relative.line_bound
#check PL01.Family.Relative.line_sharp
#check PL01.Family.Relative.bench_optimal
#check PL01.Family.Radial.critical
#check PL01.Family.Radial.combine
#check PL01.Family.Radial.support
#check PL01.Family.Radial.reaches
#check PL01.Family.Radial.smooth_bound
#check PL01.Family.Radial.closed_bound
#check PL01.Family.Radial.realize
#check PL01.Family.Radial.witness
#check PL01.Family.Radial.closed_example
#check PL01.Family.Radial.smooth_example
#check PL01.Family.Radial.best
#check PL01.Family.Radial.projection
#check PL01.Family.Radial.tilt_of
#check PL01.Family.Radial.tilt_only
#check PL01.Family.Radial.retain
#check PL01.Family.Radial.index_gt_one
#check PL01.Family.Radial.closed_power
#check PL01.Family.Radial.closed_iff
#check PL01.Family.Radial.smooth_power
#check PL01.Family.Radial.smooth_iff
#check PL01.Family.Radial.unit_power
#check PL01.Family.Radial.recover
#check PL01.Family.Radial.no_cap
#check PL01.Family.Radial.half_cap
#check PL01.Family.Radial.near_unit
#check PL01.Family.Relative.amplitude_lip
#check PL01.Family.Relative.Touch.pull
#check PL01.Family.Relative.face
#check PL01.Family.Relative.shifted_face
#check PL01.Family.Relative.all_floor
#check PL01.Family.Relative.joint
#check PL01.Family.Relative.fixed_error
#check PL01.Family.Relative.amplitude_continuous
#check PL01.Family.Relative.factor_continuous
#check PL01.Family.Relative.unique_best
#check PL01.Family.Relative.Best.every_budget
#check PL01.Family.Relative.Contact.transfer
#check PL01.Family.Relative.Contact.enclose
#check PL01.Family.Relative.Card.coords
#check PL01.Family.Relative.Card.convex_coords
#check PL01.Family.Relative.Card.before_or_at
#check PL01.Family.Relative.Card.step_lt
#check PL01.Family.Relative.witness
#check PL01.Family.Relative.angle_evaluation
#check PL01.Family.Relative.ratio_evaluation
#check PL01.Family.Relative.energy_evaluation
#check PL01.Family.Relative.Contact.rate_interval
#check PL01.Family.Relative.rounded
#check PL01.Family.Relative.ballCost_rel
#check PL01.Family.Relative.ballCost_mono
#check PL01.Family.Relative.support_global
#check PL01.Family.Relative.joint_all
#check PL01.Family.Relative.fixed_all
#check PL01.Family.Relative.ball_upper
#check PL01.Family.Relative.ball_hits
#check PL01.Family.Relative.Best.global_growth
#check PL01.Family.Relative.edge_best
#check PL01.Family.Relative.uncontrolled_best
#check PL01.Family.Relative.high_value
#check PL01.Family.Relative.aligned_exists
#check PL01.Family.Relative.Aligned.touch
#check PL01.Family.Relative.Aligned.wall
#check PL01.Family.Relative.Aligned.best
#check PL01.Family.Relative.aligned_unique
#check PL01.Family.Relative.best_iff_aligned
#check PL01.Family.Relative.diagonal_wall
#check PL01.Family.Relative.best_wall
#check PL01.Family.Relative.line_upper
#check PL01.Family.Relative.line_saddle
#check PL01.Family.Relative.View.admissible

#print axioms PL01.worst_case
#print axioms PL01.global_upper
#print axioms PL01.global_sharp
#print axioms PL01.optimal_N
#print axioms PL01.star_characterization
#print axioms PL01.strict_gap
#print axioms PL01.gap_other
#print axioms PL01.Box.counterexample
#print axioms PL01.strong_rate
#print axioms PL01.right_before
#print axioms PL01.strict_improvement
#print axioms PL01.raw_strict
#print axioms PL01.explicit_exact
#print axioms PL01.Numeric.example_four_thirds
#print axioms PL01.Numeric.example_best
#print axioms PL01.Numeric.example_breaks
#print axioms PL01.line_rate
#print axioms PL01.strict_if_differentiable
#print axioms PL01.strict_N
#print axioms PL01.strict_global
#print axioms PL01.forced_irregular
#print axioms PL01.factor_sq_right
#print axioms PL01.smooth_supremum
#print axioms PL01.smooth_attainment
#print axioms PL01.Model.energy
#print axioms PL01.step_error
#print axioms PL01.orbit_limit
#print axioms PL01.asymptotic_global
#print axioms PL01.asymptotic_sharp
#print axioms PL01.singular_limit
#print axioms PL01.Family.worst_case
#print axioms PL01.Family.global_upper
#print axioms PL01.Family.global_sharp
#print axioms PL01.Family.best_global
#print axioms PL01.Family.optimal_N
#print axioms PL01.Family.bestStep_mem
#print axioms PL01.Family.star_characterization
#print axioms PL01.Family.strict_gap
#print axioms PL01.Family.gap_other
#print axioms PL01.Family.gap_iff
#print axioms PL01.Family.convex_equiv
#print axioms PL01.Family.convex_root_unique
#print axioms PL01.Family.convex_optimum_exists
#print axioms PL01.Family.convex_best
#print axioms PL01.Family.exact_rate
#print axioms PL01.Family.normalized_rate
#print axioms PL01.Family.Pattern.exact_rate
#print axioms PL01.Family.Trace.objective_pl
#print axioms PL01.Family.Trace.objective_lower
#print axioms PL01.Family.Pattern.step_bound
#print axioms PL01.Family.root_unique
#print axioms PL01.Family.solve_critical
#print axioms PL01.Family.solve_low
#print axioms PL01.Family.S_pos
#print axioms PL01.Family.critical_limit
#print axioms PL01.Family.Check.convex_test
#print axioms PL01.Family.Check.convex_best_digits
#print axioms PL01.Family.Check.convex_breaks
#print axioms PL01.Family.Check.positive_best_digits
#print axioms PL01.Family.Check.nonmonotone
#print axioms PL01.Family.line_infimum
#print axioms PL01.Family.line_one
#print axioms PL01.Family.line_upper
#print axioms PL01.Family.global_saddle
#print axioms PL01.Family.saddle
#print axioms PL01.Family.convex_line_worst
#print axioms PL01.Family.global_line_sharp
#print axioms PL01.Family.convex_line_sharp
#print axioms PL01.Family.Pattern.strict_support
#print axioms PL01.Family.Pattern.last_strong
#print axioms PL01.Family.restart_gain
#print axioms PL01.Family.compare_constant
#print axioms PL01.Family.PairBound.repeat
#print axioms PL01.Family.PairBound.odd
#print axioms PL01.Family.Param.momentum
#print axioms PL01.Family.Param.correlation
#print axioms PL01.Family.Param.transport
#print axioms PL01.Family.Pattern.stability
#print axioms PL01.Family.exists_angle
#print axioms PL01.Family.Barrier.distance_penalty
#print axioms PL01.Family.full_path
#print axioms PL01.Family.Pattern.sharing
#print axioms PL01.Family.Param.shares
#print axioms PL01.Family.Shares.first
#print axioms PL01.Family.Shares.last
#print axioms PL01.Family.Triple.psd
#print axioms PL01.Family.Coeff.certified
#print axioms PL01.Family.Coeff.opt
#print axioms PL01.Family.unrestricted_best
#print axioms PL01.Family.unrestricted
#print axioms PL01.Family.Check.general_pair
#print axioms PL01.Family.Check.general_gain
#print axioms PL01.Family.Check.convex_pair
#print axioms PL01.Family.Check.convex_gain
#print axioms PL01.Family.Remote.slope_lip
#print axioms PL01.Family.Remote.Motion.local_model
#print axioms PL01.Family.Remote.Layout.pasted
#print axioms PL01.Family.Remote.Tilt.outgoing
#print axioms PL01.Family.Remote.avoid
#print axioms PL01.Family.Remote.seed_to_orbit
#print axioms PL01.Family.Remote.improve_param
#print axioms PL01.Family.Remote.normalized_realizes
#print axioms PL01.Family.Remote.many_steps
#print axioms PL01.Family.exact_line
#print axioms PL01.Family.Barrier.retained_distance
#print axioms PL01.Family.full_cones
#print axioms PL01.Family.Tight.orthogonal
#print axioms PL01.Family.Tight.active
#print axioms PL01.Family.Tight.gradient_energy
#print axioms PL01.Family.Tight.sweep
#print axioms PL01.Family.Tight.face
#print axioms PL01.Family.Tight.rigidity
#print axioms PL01.Family.Tight.projected
#print axioms PL01.Family.strict_two
#print axioms PL01.Family.strict_line
#print axioms PL01.Family.line_not_attained
#print axioms PL01.Family.general_line_supremum
#print axioms PL01.Family.Ultra.limit_PL
#print axioms PL01.Family.Ultra.limit_gradient
#print axioms PL01.Family.Ultra.Point.val_tendsto
#print axioms PL01.Family.Ultra.compact_observations
#print axioms PL01.Family.Ultra.Point.attain
#print axioms PL01.Family.Ultra.Point.common_derivative
#print axioms PL01.Family.Ultra.ratios_eq
#print axioms PL01.Family.Ultra.opt_worst
#print axioms PL01.Family.Ultra.Hit.overlap_eq
#print axioms PL01.Family.Ultra.max_terminal
#print axioms PL01.Family.Ultra.sensitivity
#print axioms PL01.Family.Ultra.pair_max
#print axioms PL01.Family.Ultra.pair_slope
#print axioms PL01.Family.Peak.active
#print axioms PL01.Family.Peak.stationary
#print axioms PL01.Family.Peak.gradient_energy
#print axioms PL01.Family.Peak.same
#print axioms PL01.Family.Peak.termination
#print axioms PL01.Family.Peak.sweep
#print axioms PL01.Family.Peak.face
#print axioms PL01.Family.Peak.rigidity
#print axioms PL01.Family.Barrier.translated_distance
#print axioms PL01.Family.Pattern.saturated_scale
#print axioms PL01.Family.short_hit
#print axioms PL01.Family.small_hit
#print axioms PL01.Family.elementary_strict
#print axioms PL01.Family.large_hit
#print axioms PL01.Family.Schedule.equal_iff
#print axioms PL01.Family.Schedule.tight_energy
#print axioms PL01.Family.Schedule.greatest
#print axioms PL01.Family.Schedule.necessary
#print axioms PL01.Family.Schedule.strict
#print axioms PL01.Family.Schedule.distinct
#print axioms PL01.Family.Schedule.Patch.extend
#print axioms PL01.Family.Schedule.directions
#print axioms PL01.Family.Schedule.sector_inside
#print axioms PL01.Family.Schedule.Segment.join
#print axioms PL01.Family.Schedule.Knot.straight
#print axioms PL01.Family.Schedule.bend
#print axioms PL01.Family.Schedule.advance
#print axioms PL01.Family.Schedule.short_sharp
#print axioms PL01.Family.Schedule.classification
#print axioms PL01.Family.Schedule.product_iff
#print axioms PL01.Family.PG.Split.Update.sub
#print axioms PL01.Family.PG.Split.Update.of_sub
#print axioms PL01.Family.PG.Tilt.data
#print axioms PL01.Family.PG.Tilt.min_zero
#print axioms PL01.Family.PG.Tilt.update
#print axioms PL01.Family.PG.Tilt.strict
#print axioms PL01.Family.PG.example_ratio
#print axioms PL01.Family.PG.crossing_exists
#print axioms PL01.Family.PG.Crossing.unique
#print axioms PL01.Family.PG.Crossing.gap
#print axioms PL01.Family.PG.family_gap
#print axioms PL01.Family.PG.Quad.bound
#print axioms PL01.Family.PG.Crossing.quadratic
#print axioms PL01.Family.PG.Split.Data.minimizer
#print axioms PL01.Family.PG.Split.Data.envelope
#print axioms PL01.Family.PG.Sector.separate
#print axioms PL01.Family.PG.Sector.first
#print axioms PL01.Family.PG.Sector.last
#print axioms PL01.Family.PG.Split.Update.first_band
#print axioms PL01.Family.PG.Split.Update.noPL
#print axioms PL01.Family.PG.Split.Update.last_band
#print axioms PL01.Family.PG.first_sharp
#print axioms PL01.Family.PG.last_sharp
#print axioms PL01.Family.PG.SharpBand.iterate
#print axioms PL01.Family.PG.Sector.balanced
#print axioms PL01.Family.PG.Split.Update.balanced_bound
#print axioms PL01.Family.PG.Split.Update.unit_middle
#print axioms PL01.Family.PG.Split.Data.growth_step
#print axioms PL01.Family.PG.Split.Data.growth
#print axioms PL01.Family.PG.Split.Data.unique
#print axioms PL01.Family.PG.Split.Update.largePL
#print axioms PL01.Family.PG.super_sharp
#print axioms PL01.Family.PG.short_exact
#print axioms PL01.Family.PG.unit_exact
#print axioms PL01.Family.PG.Plateau.data
#print axioms PL01.Family.PG.Plateau.update
#print axioms PL01.Family.PG.plateau_exists
#print axioms PL01.Family.PG.plateau_rational
#print axioms PL01.Family.PG.Quad.harmonic
#print axioms PL01.Family.PG.Quad.weight_bound
#print axioms PL01.Family.PG.Quad.bound_super
#print axioms PL01.Family.PG.Quad.convex_exact
#print axioms PL01.Family.PG.RankOne.data
#print axioms PL01.Family.PG.RankOne.model
#print axioms PL01.Family.PG.Quad.long
#print axioms PL01.Family.PG.plateau_gap
#print axioms PL01.Family.PG.Many.Chart.psd
#print axioms PL01.Family.PG.Many.Chart.cost
#print axioms PL01.Family.PG.Many.Chart.square
#print axioms PL01.Family.PG.Many.Chart.nonneg
#print axioms PL01.Family.PG.Sector.dual_mixed
#print axioms PL01.Family.PG.Many.Chart.distance
#print axioms PL01.Family.PG.Many.two_steps
#print axioms PL01.Family.Tight.scaled_gap
#print axioms PL01.Family.Tight.nearest
#print axioms PL01.Family.Choice.criterion
#print axioms PL01.Family.Choice.strict
#print axioms PL01.Family.Choice.second
#print axioms PL01.Family.Tight.pastCap
#print axioms PL01.Family.Tight.future
#print axioms PL01.Family.Tight.escape
#print axioms PL01.Family.near_chain
#print axioms PL01.Family.Choice.Bow.parabola
#print axioms PL01.Family.Choice.bBend
#print axioms PL01.Family.Choice.B_alt
#print axioms PL01.Family.Choice.B_lt
#print axioms PL01.Family.Choice.pastXY
#print axioms PL01.Family.Choice.pastScore
#print axioms PL01.Family.Choice.pastStrict
#print axioms PL01.Family.Choice.generators
#print axioms PL01.Family.Choice.envelopeSupport
#print axioms PL01.Family.Choice.unique
#print axioms PL01.Family.Choice.lineUnique
#print axioms PL01.Family.choice_sharp
#print axioms PL01.Family.nearest_strict
#print axioms PL01.Family.selectable_sharp
#print axioms PL01.Family.nearest_supremum
#print axioms PL01.Family.nearest_iff
#print axioms PL01.Family.unique_iff
#print axioms PL01.Family.selection
#print axioms PL01.Family.Interp.energy_half
#print axioms PL01.Family.Interp.force
#print axioms PL01.Family.Interp.necessary
#print axioms PL01.Family.Interp.attain
#print axioms PL01.Family.Interp.Rules.global_pl
#print axioms PL01.Family.Interp.Rules.reproduce
#print axioms PL01.Family.Interp.interpolation
#print axioms PL01.Family.Interp.given_parameters
#print axioms PL01.Family.Interp.tree_equiv
#print axioms PL01.Family.Interp.level_finite
#print axioms PL01.Family.Interp.Window.bounded
#print axioms PL01.Family.Interp.fixed_dimension
#print axioms PL01.Family.Interp.Tower.all_windows
#print axioms PL01.Family.Interp.arbitrary_dimension
#print axioms PL01.Family.Interp.Next.merge
#print axioms PL01.Family.Interp.Sprouts.complete
#print axioms PL01.Family.Interp.Walks.sufficient
#print axioms PL01.Family.Interp.weak_limit
#print axioms PL01.Family.Interp.rough_limit
#print axioms PL01.Family.Interp.travel_step
#print axioms PL01.Family.Interp.Descent.cut_travel
#print axioms PL01.Family.Interp.Rules.rough
#print axioms PL01.Family.Interp.walks_iff
#print axioms PL01.Family.Interp.mesh_iff
#print axioms PL01.Family.Interp.graded
#print axioms PL01.Family.Interp.graded_iff
#print axioms PL01.Family.Interp.bernstein
#print axioms PL01.Family.Interp.InnerGrid.walks
#print axioms PL01.Family.Interp.InnerGrid.sufficient
#print axioms PL01.Family.Interp.Grid.inner
#print axioms PL01.Family.Interp.Bend.reference
#print axioms PL01.Family.Interp.Table.scalar_choice
#print axioms PL01.Family.Interp.Table.Matches.combine
#print axioms PL01.Family.Interp.Table.bounds
#print axioms PL01.Family.Interp.Table.sandwich
#print axioms PL01.Family.Interp.Arity.clash
#print axioms PL01.Family.Interp.Arity.Frame.impossible
#print axioms PL01.Family.Interp.Arity.missing
#print axioms PL01.Family.Interp.Arity.arbitrary_arity
#print axioms PL01.Family.Interp.UnitCase.Valid.eqs
#print axioms PL01.Family.Interp.UnitCase.Valid.ray
#print axioms PL01.Family.Interp.UnitCase.Valid.normal
#print axioms PL01.Family.Interp.UnitCase.Valid.zero_set
#print axioms PL01.Family.Interp.UnitCase.Valid.convex
#print axioms PL01.Family.Interp.UnitCase.Valid.projection
#print axioms PL01.Family.Interp.walls_of_unit
#print axioms PL01.Family.Interp.Walls.interpolant
#print axioms PL01.Family.Interp.unit_interpolation
#print axioms PL01.Family.Interp.PairTest.refine_cells
#print axioms PL01.Family.Interp.PairTest.extremal
#print axioms PL01.Family.Interp.PairTest.Axes.cap
#print axioms PL01.Family.Interp.PairTest.velocity
#print axioms PL01.Family.Interp.PairTest.turn_exists
#print axioms PL01.Family.Interp.PairTest.Turn.min
#print axioms PL01.Family.Interp.PairTest.both
#print axioms PL01.Family.Interp.PairTest.normalized
#print axioms PL01.Family.Interp.PairTest.arc_gap
#print axioms PL01.Family.Interp.PairTest.closest
#print axioms PL01.Family.Interp.PairTest.criterion
#print axioms PL01.Family.Interp.PairTest.closed_int
#print axioms PL01.Family.Interp.PairTest.check_iff
#print axioms PL01.Family.Interp.PairTest.closed_test
#print axioms PL01.Family.Interp.PairTest.threshold
#print axioms PL01.Family.Interp.PairTest.separates
#print axioms PL01.Family.Oracle.Level.hides
#print axioms PL01.Family.Oracle.Axis.preserve
#print axioms PL01.Family.Oracle.Bundle.global_pl
#print axioms PL01.Family.Oracle.Bundle.last
#print axioms PL01.Family.Oracle.Segment.velocity
#print axioms PL01.Family.Oracle.Axis.peak
#print axioms PL01.Family.Oracle.Segment.extend
#print axioms PL01.Family.Oracle.Patch.identical
#print axioms PL01.Family.Oracle.Regime.unique
#print axioms PL01.Family.Oracle.Rate.patch
#print axioms PL01.Family.Oracle.final_patch
#print axioms PL01.Family.Oracle.track
#print axioms PL01.Family.Oracle.instance_for
#print axioms PL01.Family.Oracle.lower
#print axioms PL01.Family.Oracle.gd_guarantee
#print axioms PL01.Family.Oracle.adaptive
#print axioms PL01.Family.Oracle.from_origin
#print axioms PL01.Family.Oracle.between
#print axioms PL01.Family.Oracle.uniform_bounds
#print axioms PL01.Family.Oracle.cubic
#print axioms PL01.Family.Oracle.Ill.Cell.bundle
#print axioms PL01.Family.Oracle.Ill.added
#print axioms PL01.Family.Oracle.Ill.Stage.pinned
#print axioms PL01.Family.Oracle.Ill.Stage.same
#print axioms PL01.Family.Oracle.Ill.first_axis
#print axioms PL01.Family.Oracle.Ill.next_axis
#print axioms PL01.Family.Oracle.Ill.Trace.result
#print axioms PL01.Family.Oracle.Ill.box_lower
#print axioms PL01.Family.Oracle.Ill.adversary
#print axioms PL01.Family.Oracle.Ill.anchored
#print axioms PL01.Family.Oracle.Ill.linear_lower
#print axioms PL01.Family.Oracle.Ill.proximal
#print axioms PL01.Family.Oracle.Ill.Fence.cap
#print axioms PL01.Family.Oracle.Ill.Bound.step
#print axioms PL01.Family.Oracle.Ill.Bound.finish
#print axioms PL01.Family.Oracle.Ill.invariant
#print axioms PL01.Family.Oracle.Ill.final_fence
#print axioms PL01.Family.Oracle.Ill.guarantee
#print axioms PL01.Family.Oracle.Ill.method
#print axioms PL01.Family.Oracle.Ill.sandwich
#print axioms PL01.Family.Oracle.Ill.expansion
#print axioms PL01.Family.Interp.Arcs.Law.choose_peak
#print axioms PL01.Family.Interp.Arcs.Peak.gap
#print axioms PL01.Family.Interp.Arcs.Law.pieces
#print axioms PL01.Family.Interp.Arcs.Traced.grid
#print axioms PL01.Family.Interp.Arcs.unit_strict
#print axioms PL01.Family.Interp.Arcs.minimize
#print axioms PL01.Family.Interp.Arcs.Best.kkt
#print axioms PL01.Family.Interp.Arcs.finite_net
#print axioms PL01.Family.Interp.Arcs.continuous_net
#print axioms PL01.Family.Interp.Arcs.Net.no_jump
#print axioms PL01.Family.Interp.Arcs.Net.law
#print axioms PL01.Family.Interp.Arcs.Net.derivative
#print axioms PL01.Family.Interp.Arcs.span_deriv
#print axioms PL01.Family.Interp.Arcs.Net.segment
#print axioms PL01.Family.Interp.Arcs.Net.finite
#print axioms PL01.Family.Interp.Arcs.single_limit
#print axioms PL01.Family.Interp.Arcs.route_limit
#print axioms PL01.Family.Interp.Arcs.necessity
#print axioms PL01.Family.Interp.Arcs.Formula.sufficient
#print axioms PL01.Family.Interp.Arcs.formula_iff
#print axioms PL01.Family.Interp.Arcs.Checks.iff
#print axioms PL01.Family.Interp.Arcs.audit_iff
#print axioms PL01.Family.Interp.Arcs.tree_iff
#print axioms PL01.Family.Interp.Arcs.reduced_test
#print axioms PL01.Family.Interp.Arcs.forward
#print axioms PL01.Family.Interp.Arcs.backward
#print axioms PL01.Family.Interp.finite_interpolation
#print axioms PL01.Family.Coin.place
#print axioms PL01.Family.Coin.Reply.realize
#print axioms PL01.Family.Coin.Sheet.reply
#print axioms PL01.Family.Coin.Small.plan
#print axioms PL01.Family.Coin.deterministic
#print axioms PL01.Family.Coin.dimension_six
#print axioms PL01.Family.Coin.Scheme.Short.prices
#print axioms PL01.Family.Coin.Prices.balance
#print axioms PL01.Family.Coin.variance
#print axioms PL01.Family.Coin.Round.path_cost
#print axioms PL01.Family.Coin.Round.decrease
#print axioms PL01.Family.Coin.Model.slide
#print axioms PL01.Family.Coin.Round.price
#print axioms PL01.Family.Coin.Round.expected
#print axioms PL01.Family.Coin.lottery
#print axioms PL01.Family.Coin.unit_lower
#print axioms PL01.Family.Coin.Range.upper
#print axioms PL01.Family.Coin.Range.lower
#print axioms PL01.Family.Coin.separation
#print axioms PL01.Family.Coin.valid
#print axioms PL01.Family.Coin.Model.coco
#print axioms PL01.Family.Coin.row_output
#print axioms PL01.Family.Coin.Perturbed.close
#print axioms PL01.Family.Coin.Perturbed.loss
#print axioms PL01.Family.Coin.Perturbed.rounded
#print axioms PL01.Family.Coin.Read.early
#print axioms PL01.Family.Coin.Range.robust
#print axioms PL01.Family.Coin.Range.robust_lower
#print axioms PL01.Family.Coin.robust_separation
#print axioms PL01.Family.Relative.raised_pl
#print axioms PL01.Family.Relative.raised_strong
#print axioms PL01.Family.Relative.center_exists
#print axioms PL01.Family.Relative.Center.back_pl
#print axioms PL01.Family.Relative.Center.lower_support
#print axioms PL01.Family.Relative.equal_path
#print axioms PL01.Family.Relative.price_bound
#print axioms PL01.Family.Relative.price_hit
#print axioms PL01.Family.Relative.price_mono
#print axioms PL01.Family.Relative.price_ratio
#print axioms PL01.Family.Relative.price_cont
#print axioms PL01.Family.Relative.weighted_ivt
#print axioms PL01.Family.Relative.invert
#print axioms PL01.Family.Relative.step_iff
#print axioms PL01.Family.Relative.price_upper
#print axioms PL01.Family.Relative.price_hits
#print axioms PL01.Family.Relative.lag_spec
#print axioms PL01.Family.Relative.sharp
#print axioms PL01.Family.Relative.price_eq
#print axioms PL01.Family.Relative.contracts
#print axioms PL01.Family.Relative.global_upper
#print axioms PL01.Family.Relative.global_sharp
#print axioms PL01.Family.Relative.worst_case
#print axioms PL01.Family.Relative.boundary_high
#print axioms PL01.Family.Relative.boundary_low
#print axioms PL01.Family.Relative.negative
#print axioms PL01.Family.Relative.uncontrolled
#print axioms PL01.Family.Relative.small_eq
#print axioms PL01.Family.Relative.strong_all
#print axioms PL01.Family.Relative.strict_iff
#print axioms PL01.Family.Relative.line_bound
#print axioms PL01.Family.Relative.line_sharp
#print axioms PL01.Family.Relative.bench_optimal
#print axioms PL01.Family.Radial.critical
#print axioms PL01.Family.Radial.combine
#print axioms PL01.Family.Radial.support
#print axioms PL01.Family.Radial.reaches
#print axioms PL01.Family.Radial.smooth_bound
#print axioms PL01.Family.Radial.closed_bound
#print axioms PL01.Family.Radial.realize
#print axioms PL01.Family.Radial.witness
#print axioms PL01.Family.Radial.closed_example
#print axioms PL01.Family.Radial.smooth_example
#print axioms PL01.Family.Radial.best
#print axioms PL01.Family.Radial.projection
#print axioms PL01.Family.Radial.tilt_of
#print axioms PL01.Family.Radial.tilt_only
#print axioms PL01.Family.Radial.retain
#print axioms PL01.Family.Radial.index_gt_one
#print axioms PL01.Family.Radial.closed_power
#print axioms PL01.Family.Radial.closed_iff
#print axioms PL01.Family.Radial.smooth_power
#print axioms PL01.Family.Radial.smooth_iff
#print axioms PL01.Family.Radial.unit_power
#print axioms PL01.Family.Radial.recover
#print axioms PL01.Family.Radial.no_cap
#print axioms PL01.Family.Radial.half_cap
#print axioms PL01.Family.Radial.near_unit
#print axioms PL01.Family.Relative.amplitude_lip
#print axioms PL01.Family.Relative.Touch.pull
#print axioms PL01.Family.Relative.face
#print axioms PL01.Family.Relative.shifted_face
#print axioms PL01.Family.Relative.all_floor
#print axioms PL01.Family.Relative.joint
#print axioms PL01.Family.Relative.fixed_error
#print axioms PL01.Family.Relative.amplitude_continuous
#print axioms PL01.Family.Relative.factor_continuous
#print axioms PL01.Family.Relative.unique_best
#print axioms PL01.Family.Relative.Best.every_budget
#print axioms PL01.Family.Relative.Contact.transfer
#print axioms PL01.Family.Relative.Contact.enclose
#print axioms PL01.Family.Relative.Card.coords
#print axioms PL01.Family.Relative.Card.convex_coords
#print axioms PL01.Family.Relative.Card.before_or_at
#print axioms PL01.Family.Relative.Card.step_lt
#print axioms PL01.Family.Relative.witness
#print axioms PL01.Family.Relative.angle_evaluation
#print axioms PL01.Family.Relative.ratio_evaluation
#print axioms PL01.Family.Relative.energy_evaluation
#print axioms PL01.Family.Relative.Contact.rate_interval
#print axioms PL01.Family.Relative.rounded
#print axioms PL01.Family.Relative.ballCost_rel
#print axioms PL01.Family.Relative.ballCost_mono
#print axioms PL01.Family.Relative.support_global
#print axioms PL01.Family.Relative.joint_all
#print axioms PL01.Family.Relative.fixed_all
#print axioms PL01.Family.Relative.ball_upper
#print axioms PL01.Family.Relative.ball_hits
#print axioms PL01.Family.Relative.Best.global_growth
#print axioms PL01.Family.Relative.edge_best
#print axioms PL01.Family.Relative.uncontrolled_best
#print axioms PL01.Family.Relative.high_value

#print axioms PL01.Family.Relative.aligned_exists
#print axioms PL01.Family.Relative.Aligned.touch
#print axioms PL01.Family.Relative.Aligned.wall
#print axioms PL01.Family.Relative.Aligned.best
#print axioms PL01.Family.Relative.aligned_unique
#print axioms PL01.Family.Relative.best_iff_aligned
#print axioms PL01.Family.Relative.diagonal_wall
#print axioms PL01.Family.Relative.best_wall
#print axioms PL01.Family.Relative.line_upper
#print axioms PL01.Family.Relative.line_saddle
#print axioms PL01.Family.Relative.View.admissible
