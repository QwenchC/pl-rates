import Family.IPMerge
import Family.IPCaps
import Family.IPUnit
import Family.IPQuarter
import Family.AProject
import Papers.Attain
import Papers.Anchored
import Papers.ArcZero
import Papers.PlanarArity
import Papers.RateAlgebra
import Papers.VariableData
import Papers.DefinableMaximum
import Papers.CountableRules
import Papers.GramProgram
import Papers.LocalInputs
import Papers.RateTranscendental
import Papers.GentianTable
import Papers.HyssopValue
import Papers.IlexResult
import Papers.CypressVariable
/-! Interpolation and finite optimization programs. Dependency checks below include every declaration cited in the paper index. -/
#print axioms PL01.Family.Interp.Table.maximum
#print axioms PL01.Family.Interp.Table.two_sided
#print axioms PL01.Family.Interp.Anchor.normalized
#print axioms PL01.Family.Interp.Anchor.Ends.sharp
#print axioms PL01.Family.Interp.Billiard.finiteall
#print axioms PL01.Family.Interp.Billiard.Test.finite_test
#print axioms PL01.Family.Interp.Billiard.StepArc.speed
#print axioms PL01.Family.Interp.Billiard.Test.zero_time
#print axioms PL01.Family.Interp.Flow.signed_path
#print axioms PL01.Family.Interp.CurveHull.Trail.reconstruct
#print axioms PL01.Family.Interp.PlaneTest.planar_arity
#print axioms PL01.Family.RealSigns.project
#print axioms PL01.Family.RealSigns.Sector.fold_good
#print axioms PL01.Family.RealSigns.Rates.classification
#print axioms PL01.Family.RealSigns.Rates.algebraic_values
#print axioms PL01.Family.RealSigns.Rates.transcendental_values
#print axioms PL01.Family.RealSigns.Charts.Room.trace
#print axioms PL01.Family.RealSigns.Charts.classification
#print axioms PL01.Family.RealSigns.Charts.subanalytic
#print axioms PL01.Family.Interp.countable_witness
#print axioms PL01.Family.Interp.Rules.original_inf
#print axioms PL01.Family.Interp.FiniteGram.capped
#print axioms PL01.Family.Interp.FiniteGram.uncapped
#print axioms PL01.Family.RealSigns.Rates.angular_reduction
#print axioms PL01.Family.RealSigns.Rates.angle_obstruction
#print axioms PL01.Family.RealSigns.Rates.flat_only
#print axioms PL01.Family.RealSigns.Rates.mixed_only
#print axioms Complex.transcendental_exp
#print axioms Setup.gelfondSchneider
#print axioms PL01.Family.RealSigns.Rates.hermite
#print axioms PL01.Family.RealSigns.Rates.power_exclusion
#print axioms PL01.Family.RealSigns.Rates.transcendental_rate
#print axioms PL01.Family.Interp.Table.Example.Path.lower_witness
#print axioms PL01.Family.Interp.Table.Example.Form.sound
#print axioms PL01.Family.Interp.Table.Example.Dual.Report.sound
#print axioms PL01.Family.Interp.Table.Example.Dual.Invoice.upper
#print axioms PL01.Family.Interp.Table.Example.Dual.Invoice.actual
#print axioms PL01.Family.Interp.Table.Example.samples
#print axioms PL01.Family.Interp.Table.Example.schedule_set
#print axioms PL01.Family.Interp.Table.Example.performance_table
#print axioms PL01.Family.Interp.Table.Example.order_effect
#print axioms PL01.Family.Interp.Table.Example.disjoint
#print axioms PL01.Family.Interp.Table.Example.short
#print axioms PL01.Family.Interp.Table.Example.Row0.certified_inner
#print axioms PL01.Family.Interp.Table.Example.Row0.certified_outer
#print axioms PL01.Family.Interp.Table.Example.Row1.certified_inner
#print axioms PL01.Family.Interp.Table.Example.Row1.certified_outer
#print axioms PL01.Family.Interp.Table.Example.Row2.certified_inner
#print axioms PL01.Family.Interp.Table.Example.Row2.certified_outer
#print axioms PL01.Family.Interp.Table.Example.Row3.certified_inner
#print axioms PL01.Family.Interp.Table.Example.Row3.certified_outer
#print axioms PL01.Family.Seventh.first_boundary
#print axioms PL01.Family.Seventh.inversion
#print axioms PL01.Family.Seventh.short_value
#print axioms PL01.Family.Seventh.four_thirds
#print axioms PL01.Family.Seventh.half_angle
#print axioms PL01.Family.Seventh.root_polynomial
#print axioms PL01.Family.Seventh.strict_poly
#print axioms PL01.Family.Seventh.unique_root
#print axioms PL01.Family.Seventh.value_root
#print axioms PL01.Family.Seventh.Q_digits
#print axioms PL01.Family.Seventh.H_digits
#print axioms PL01.Family.RealSigns.Semidefinite.project_vector
#print axioms PL01.Family.RealSigns.Semidefinite.cone
#print axioms PL01.Family.RealSigns.Semidefinite.algebraic_sup
#print axioms PL01.Family.RealSigns.Semidefinite.algebraic_inf
#print axioms PL01.Family.RealSigns.Semidefinite.Program.finite_optimum
#print axioms PL01.Family.RealSigns.Semidefinite.obstruction
#print axioms PL01.Family.RealSigns.Charts.obstruction_after
#print axioms PL01.Family.RealSigns.Charts.Coordinates.translated
#print axioms PL01.Family.RealSigns.Charts.Coordinates.polynomial
#print axioms PL01.Family.RealSigns.Charts.Coordinates.coordinate_test
#print axioms PL01.Family.RealSigns.Charts.Coordinates.sign_criterion
#print axioms PL01.Family.RealSigns.Charts.Coordinates.subanalytic
#print axioms PL01.Family.Interp.given_parameters
#print axioms PL01.Family.Interp.interpolation
#print axioms PL01.Family.Interp.necessary
#print axioms PL01.Family.Interp.Rules.realizes
#print axioms PL01.Family.Interp.support_iff
#print axioms PL01.Family.Interp.energy_half
#print axioms PL01.Family.Interp.level_finite
#print axioms PL01.Family.Interp.fixed_dimension
#print axioms PL01.Family.Interp.arbitrary_dimension
#print axioms PL01.Family.Interp.FiniteGram.realize
#print axioms PL01.Family.Interp.FiniteGram.rotate
#print axioms PL01.Family.Interp.FiniteGram.Rep.window
#print axioms PL01.Family.Interp.FiniteGram.Rep.rows
#print axioms PL01.Family.Interp.unit_interpolation
#print axioms PL01.Family.Interp.walls_of_unit
#print axioms PL01.Family.Interp.walks_iff
#print axioms PL01.Family.Interp.Rules.chain
#print axioms PL01.Family.Interp.weak_limit
#print axioms PL01.Family.Interp.Rules.rough
#print axioms PL01.Family.Interp.PairTest.closed_test
#print axioms PL01.Family.Interp.PairTest.check_iff
#print axioms PL01.Family.Interp.PairTest.closed_int
#print axioms PL01.Family.Interp.PairTest.closest
#print axioms PL01.Family.Interp.PairTest.criterion
#print axioms PL01.Family.Interp.Anchor.Ends.need
#print axioms PL01.Family.Interp.Anchor.Ends.enough
#print axioms PL01.Family.Interp.Billiard.curved_stroke
#print axioms PL01.Family.Interp.Billiard.linear_stroke
#print axioms PL01.Family.Interp.Billiard.time_angle
#print axioms PL01.Family.Interp.Arcs.Law.finite
#print axioms PL01.Family.Interp.Arcs.necessity
#print axioms PL01.Family.Interp.Arcs.formula_iff
#print axioms PL01.Family.Interp.Arcs.finite_test
#print axioms PL01.Family.Interp.Arcs.reduced_test
#print axioms PL01.Family.Interp.finite_interpolation
#print axioms PL01.Family.RealSigns.Charts.obstruction
#print axioms PL01.Family.RealSigns.Charts.extract
#print axioms PL01.Family.Interp.PlaneTest.Layout.impossible
#print axioms PL01.Family.Interp.PlaneTest.Layout.repairs
#print axioms PL01.Family.Interp.PlaneTest.obstruction
#print axioms PL01.Family.Interp.Table.bounds
#print axioms PL01.Family.Interp.Table.repair_all
#print axioms PL01.Family.Interp.Table.estimate
#print axioms PL01.Family.Interp.Table.compressed
#print axioms PL01.Family.Interp.Table.doubling
#print axioms PL01.Family.RealSigns.Rates.rate_graph
#print axioms PL01.Family.RealSigns.Rates.scale
#print axioms PL01.Family.RealSigns.Rates.flat_algebraic
