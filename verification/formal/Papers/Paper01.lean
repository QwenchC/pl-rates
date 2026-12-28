import PL01
import Family.Global
import Family.Digits
import Family.Rounded
import Family.Obstruction
import Family.FirstOrder
import Family.Classify
import Family.Selection
import Papers.GlobalConvex
import Papers.OrbitPlane
import Papers.FiniteCenter
import Papers.FlowUniform
import Papers.LiftHeights
import Papers.Semidefinite
import Papers.RealLine
import Papers.SmoothLine
import Papers.TwoMinima
import Papers.StopRule
import Papers.ScheduleCases
import Papers.EndpointValues
import Papers.FennelTable
/-! Sharp gradient descent under a lower curvature bound. Dependency checks below include every declaration cited in the paper index. -/
#print axioms PL01.Family.worst_case
#print axioms PL01.Family.optimal_N
#print axioms PL01.Family.Bend.global_convex
#print axioms PL01.Family.Bend.compare
#print axioms PL01.Family.common_path
#print axioms PL01.Family.Pattern.lifted_curve
#print axioms PL01.Family.Pattern.lifted_vertex
#print axioms PL01.Family.line_family
#print axioms PL01.Family.Tail.basin
#print axioms PL01.Family.Gauss.analytic_sup
#print axioms PL01.Family.Gauss.smooth_sup
#print axioms PL01.Family.Gauss.analytic_excluded
#print axioms PL01.Family.Gauss.smooth_excluded
#print axioms PL01.Family.irregular_orbit
#print axioms PL01.Family.terminal_rate
#print axioms PL01.Family.terminal_irregular
#print axioms PL01.Family.on_plane
#print axioms PL01.Family.Pattern.share_finite
#print axioms PL01.Family.Ultra.Critical.first_variation
#print axioms PL01.Family.matrix_critical
#print axioms PL01.Family.Remote.smooth_line
#print axioms PL01.Family.Ties.farther
#print axioms PL01.Family.FreeArc.compare
#print axioms PL01.Family.Schedule.schedule_result
#print axioms PL01.Family.selection
#print axioms PL01.Family.Peak.rigidity
#print axioms PL01.Family.Ultra.compact_observations
#print axioms PL01.Family.restart_gain
#print axioms PL01.Family.endpoint_values
#print axioms PL01.Family.Tail.both
#print axioms PL01.Family.terminal_quadratic
#print axioms PL01.Family.Search.arbitrary_attainment
#print axioms PL01.Family.Search.all_rules
#print axioms PL01.Family.Search.finite_iff
#print axioms PL01.Family.Search.one_step
#print axioms PL01.Family.Search.criterion
#print axioms PL01.Family.Search.five
#print axioms PL01.Family.Search.origin_range
#print axioms PL01.Family.Search.phase_low
#print axioms PL01.Family.Search.phase_high
#print axioms PL01.Family.Search.table
#print axioms PL01.Family.global_sharp
#print axioms PL01.Family.exact_rate
#print axioms PL01.Family.factor_low
#print axioms PL01.Family.factor_crit
#print axioms PL01.Family.factor_high
#print axioms PL01.Family.critical_zero_pos
#print axioms PL01.Family.critical_mono
#print axioms PL01.Family.lowD_mono
#print axioms PL01.Family.boundary_eq
#print axioms PL01.Family.boundary_lt
#print axioms PL01.Family.lowSolve_spec
#print axioms PL01.Family.critSolve_spec
#print axioms PL01.Family.Bend.exact_base
#print axioms PL01.Family.Bend.strict_arc
#print axioms PL01.Family.Bend.rate_strict
#print axioms PL01.Family.star_characterization
#print axioms PL01.Family.star_interval
#print axioms PL01.Family.star_root
#print axioms PL01.Family.optimum_interior
#print axioms PL01.Family.translate_error
#print axioms PL01.Family.FreeArc.integral
#print axioms PL01.Family.FreeArc.coord
#print axioms PL01.Family.FreeArc.cvx
#print axioms PL01.Family.Pattern.step_bound
#print axioms PL01.Family.Pattern.cosine
#print axioms PL01.Family.Pattern.sector_cos
#print axioms PL01.Family.Pattern.supported
#print axioms PL01.Family.Trace.least_raw
#print axioms PL01.Family.Trace.support_pl
#print axioms PL01.Family.Trace.objective_pl
#print axioms PL01.Family.residual
#print axioms PL01.Family.Ties.identify
#print axioms PL01.Family.irregular
#print axioms PL01.Family.Gauss.preservation
#print axioms PL01.Family.Gauss.approximate
#print axioms PL01.Family.Tail.strong_local
#print axioms PL01.Family.Tail.local_quadratic
#print axioms PL01.orbit_limit
#print axioms PL01.Family.Peak.gradient_energy
#print axioms PL01.Family.Peak.next_energy
#print axioms PL01.Family.Peak.angle
#print axioms PL01.Family.peak_chain
#print axioms PL01.Family.zig_cos
#print axioms PL01.Family.simultaneous_finite
#print axioms PL01.Family.global_saddle
#print axioms PL01.Family.line_one
#print axioms PL01.Family.Remote.plane_run
#print axioms PL01.Family.exact_line
#print axioms PL01.Family.chosen_iff
#print axioms PL01.Family.Param.general_blocks
#print axioms PL01.Family.general_line_supremum
#print axioms PL01.Family.Ultra.compact_range
#print axioms PL01.Family.Ultra.Point.attain
#print axioms PL01.Family.Ultra.Point.common_derivative
#print axioms PL01.Family.Ultra.Point.variation
#print axioms PL01.Family.Ultra.Point.uniform_slope
#print axioms PL01.Family.Schedule.product_iff
#print axioms PL01.Family.Schedule.short_sharp
#print axioms PL01.Family.Schedule.strict
#print axioms PL01.Family.Ultra.Critical.corrected_point
#print axioms PL01.Family.Ultra.Critical.overlap_formula
#print axioms PL01.Family.PairBound.repeat
#print axioms PL01.Family.PairBound.odd
#print axioms PL01.Family.compare_constant
#print axioms PL01.Family.Triple.full_psd
#print axioms PL01.Family.matrix_bound
