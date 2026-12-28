import Papers.Geometry
import Papers.MissingTerm
import Papers.PerturbationUnique
import Papers.Uniform
import Papers.ProfileEnd
import Papers.ProfileSmall
import Papers.PetalAdmit
import Papers.AsterTerminal
import Papers.AsterMinimax
import Papers.SlateVerdict
import Papers.CedarDPath
import Papers.CedarGPath
import Papers.CedarBPath
import Papers.CedarAPath
import Papers.CedarUPath
import Papers.OpalRates
import Papers.OpalPlace3
import Papers.OpalPlace0
import Papers.OpalURead
import Papers.FlaxHalf
import Papers.OasisHalf
import Papers.HazelGPath
import Papers.HazelBPath
import Papers.HazelAPath
import Papers.HazelUPath
import Papers.IrisDirect
import Papers.JuniperExact
import Papers.NettleHalf
import Papers.RaftResult
import Papers.SpruceAnalytic
import Papers.WillowJump
import Papers.YarrowJunction
import Papers.ZephyrMaximum
import Papers.AcornProfile
import Papers.BloomResult
import Papers.DahliaBenchmark
import Papers.ElderUnique
/-! Two-query oracle guarantees and the corrected perturbation. Dependency checks below include every declaration cited in the paper index. -/
#print axioms PL01.Family.TwoQuery.interpolation
#print axioms PL01.Family.TwoQuery.Planar.minimax
#print axioms PL01.Family.TwoQuery.Dual.Certificate.original
#print axioms PL01.Family.TwoQuery.Dual.counterexample
#print axioms PL01.Family.TwoQuery.Dual.Certificate.signed_iff
#print axioms PL01.Family.TwoQuery.Dual.Certificate.unique_repair
#print axioms PL01.Family.TwoQuery.Dual.Certificate.master
#print axioms PL01.Family.TwoQuery.Dual.Coin.from_geometry
#print axioms PL01.Family.TwoQuery.Profile.reference
#print axioms PL01.Family.TwoQuery.Profile.gain_identity
#print axioms PL01.Family.TwoQuery.Profile.gain_limit
#print axioms PL01.Family.TwoQuery.Profile.positive_small
#print axioms PL01.Family.TwoQuery.Profile.root_series
#print axioms PL01.Family.TwoQuery.Profile.gain_series
#print axioms PL01.Family.TwoQuery.Profile.leading_gain
#print axioms PL01.Family.TwoQuery.Pattern.Sector.inv_eq
#print axioms PL01.Family.TwoQuery.Pattern.Sector.area_eq
#print axioms PL01.Family.TwoQuery.Pattern.Sector.first_eq
#print axioms PL01.Family.TwoQuery.Pattern.Sector.second_eq
#print axioms PL01.Family.TwoQuery.Pattern.First.margins
#print axioms PL01.Family.TwoQuery.Pattern.Second.margins
#print axioms PL01.Family.TwoQuery.Pattern.West.first
#print axioms PL01.Family.TwoQuery.Pattern.East.second
#print axioms PL01.Family.TwoQuery.Pattern.West.truncated
#print axioms PL01.Family.TwoQuery.Pattern.East.pair_only
#print axioms PL01.Family.TwoQuery.Pattern.regular
#print axioms PL01.Family.TwoQuery.Pattern.Needs.cover
#print axioms PL01.Family.TwoQuery.Pattern.Landing.from_paths
#print axioms PL01.Family.TwoQuery.Pattern.prelude
#print axioms PL01.Family.TwoQuery.Pattern.Docked.extend
#print axioms PL01.Family.TwoQuery.Pattern.Fit.regular
#print axioms PL01.Family.TwoQuery.Pattern.Fit.follows₀
#print axioms PL01.Family.TwoQuery.Pattern.Fit.follows₁
#print axioms PL01.Family.TwoQuery.Pattern.Fit.weight_lemma
#print axioms PL01.Family.TwoQuery.Pattern.Fit.atom₀
#print axioms PL01.Family.TwoQuery.Pattern.Fit.atom₁
#print axioms PL01.Family.TwoQuery.Pattern.Fit.before₀
#print axioms PL01.Family.TwoQuery.Pattern.Fit.before₁
#print axioms PL01.Family.TwoQuery.Pattern.Fit.K₀
#print axioms PL01.Family.TwoQuery.Pattern.Fit.K₁
#print axioms PL01.Family.TwoQuery.Pattern.Fit.moment
#print axioms PL01.Family.TwoQuery.Pattern.Fit.signs
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.balance
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.certificate
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.upper
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.third_identity
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.third_bounds
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.base
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.plane
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.attain
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.exact_value
#print axioms PL01.Family.TwoQuery.Pattern.Fit.visible
#print axioms PL01.Family.TwoQuery.Pattern.Fit.profile
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.coin
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.tangent
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.vary
#print axioms PL01.Family.TwoQuery.Slate.Correct.mul
#print axioms PL01.Family.TwoQuery.Slate.Correct.quot
#print axioms PL01.Family.TwoQuery.Slate.Correct.root
#print axioms PL01.Family.TwoQuery.Slate.Correct.phi
#print axioms PL01.Family.TwoQuery.Slate.Expr.link
#print axioms PL01.Family.TwoQuery.Slate.Tube.analytic
#print axioms PL01.Family.TwoQuery.Slate.Shrink.nonsingular
#print axioms PL01.Family.TwoQuery.Slate.Patch.Tested.system
#print axioms PL01.Family.TwoQuery.Slate.Patch.Tested.isolated
#print axioms PL01.Family.TwoQuery.Slate.Patch.Tested.positive_value
#print axioms PL01.Family.TwoQuery.Slate.Patch.Tested.negative_value
#print axioms PL01.Family.TwoQuery.Slate.Patch.Tested.observe_complex
#print axioms PL01.Family.TwoQuery.Slate.Delta.regular
#print axioms PL01.Family.TwoQuery.Slate.Delta.solution
#print axioms PL01.Family.TwoQuery.Slate.Gamma.regular
#print axioms PL01.Family.TwoQuery.Slate.Gamma.solution
#print axioms PL01.Family.TwoQuery.Slate.Beta.regular
#print axioms PL01.Family.TwoQuery.Slate.Beta.solution
#print axioms PL01.Family.TwoQuery.Slate.Alpha.regular
#print axioms PL01.Family.TwoQuery.Slate.Alpha.solution
#print axioms PL01.Family.TwoQuery.Slate.Upper.regular
#print axioms PL01.Family.TwoQuery.Slate.Upper.solution
#print axioms PL01.Family.TwoQuery.Slate.Delta.locate
#print axioms PL01.Family.TwoQuery.Slate.Gamma.locate
#print axioms PL01.Family.TwoQuery.Slate.Beta.locate
#print axioms PL01.Family.TwoQuery.Slate.Alpha.locate
#print axioms PL01.Family.TwoQuery.Slate.thirdDigits
#print axioms PL01.Family.TwoQuery.Slate.secondDigits
#print axioms PL01.Family.TwoQuery.Slate.firstDigits
#print axioms PL01.Family.TwoQuery.Slate.stepDigits
#print axioms PL01.Family.TwoQuery.Slate.JoinOne.same
#print axioms PL01.Family.TwoQuery.Slate.JoinTwo.same
#print axioms PL01.Family.TwoQuery.Slate.Alpha.solve
#print axioms PL01.Family.TwoQuery.Slate.Beta.solve
#print axioms PL01.Family.TwoQuery.Slate.Gamma.solve_if
#print axioms PL01.Family.TwoQuery.Slate.regular_rates
#print axioms PL01.Family.TwoQuery.Slate.JoinThree.same
#print axioms PL01.Family.TwoQuery.Slate.JoinThree.same_shape
#print axioms PL01.Family.TwoQuery.Slate.Gamma.solve
#print axioms PL01.Family.TwoQuery.Slate.Delta.solved
#print axioms PL01.Family.TwoQuery.Slate.Delta.solve
#print axioms PL01.Family.TwoQuery.Slate.lower_half_rates
#print axioms PL01.Family.TwoQuery.Slate.JoinHalf.same_shape
#print axioms PL01.Family.TwoQuery.Slate.Upper.solve
#print axioms PL01.Family.TwoQuery.Slate.solution_all
#print axioms PL01.Family.TwoQuery.Slate.guaranteed
#print axioms PL01.Family.TwoQuery.Slate.coin
#print axioms PL01.Family.TwoQuery.Slate.moment_discrepancy
#print axioms PL01.Family.TwoQuery.Slate.printed_moment_false
#print axioms PL01.Family.TwoQuery.Slate.corrected_moment
#print axioms PL01.Family.TwoQuery.Slate.Upper.recovery
#print axioms PL01.Family.TwoQuery.Slate.Plane.Disk.convex_bound
#print axioms PL01.Family.TwoQuery.Slate.Plane.Holds.derivative
#print axioms PL01.Family.TwoQuery.Slate.Plane.Guide.accept
#print axioms PL01.Family.TwoQuery.Slate.Plane.Sweep.transfer
#print axioms PL01.Family.TwoQuery.Slate.Delta.routes
#print axioms PL01.Family.TwoQuery.Slate.Gamma.routes
#print axioms PL01.Family.TwoQuery.Slate.Beta.routes
#print axioms PL01.Family.TwoQuery.Slate.Alpha.routes
#print axioms PL01.Family.TwoQuery.Slate.Upper.routes
#print axioms PL01.Family.TwoQuery.Slate.Delta.Data.Small.limit
#print axioms PL01.Family.TwoQuery.Slate.Delta.low
#print axioms PL01.Family.TwoQuery.Slate.Variation.sag_slope
#print axioms PL01.Family.TwoQuery.Slate.Delta.Data.Solved.level
#print axioms PL01.Family.TwoQuery.Slate.Delta.within
#print axioms PL01.Family.TwoQuery.Slate.Delta.full
#print axioms PL01.Family.TwoQuery.Slate.Delta.exact
#print axioms PL01.Family.TwoQuery.Pattern.bill_mono
#print axioms PL01.Family.TwoQuery.Pattern.Free.first
#print axioms PL01.Family.TwoQuery.Pattern.Free.second
#print axioms PL01.Family.TwoQuery.Slate.Motion.Along.price_rate
#print axioms PL01.Family.TwoQuery.Slate.Motion.Along.stationary
#print axioms PL01.Family.TwoQuery.Slate.Motion.Along.compare_deriv
#print axioms PL01.Family.TwoQuery.Slate.Motion.Along.lock
#print axioms PL01.Family.TwoQuery.Slate.Motion.LocalParam.Legal.proper
#print axioms PL01.Family.TwoQuery.Slate.Motion.Sample.Safe.showAt
#print axioms PL01.Family.TwoQuery.Slate.Motion.Slide.alpha_end
#print axioms PL01.Family.TwoQuery.Slate.Motion.gamma_full
#print axioms PL01.Family.TwoQuery.Slate.Motion.beta_full
#print axioms PL01.Family.TwoQuery.Slate.Motion.alpha_full
#print axioms PL01.Family.TwoQuery.Slate.Motion.first_half
#print axioms PL01.Family.TwoQuery.Slate.Motion.half_exact
#print axioms PL01.Family.TwoQuery.Pattern.cost_falling
#print axioms PL01.Family.TwoQuery.Pattern.Side.realize
#print axioms PL01.Family.TwoQuery.Pattern.Free.dock
#print axioms PL01.Family.TwoQuery.Slate.Plane.guide_sound
#print axioms PL01.Family.TwoQuery.Slate.Upper.Certified.routes
#print axioms PL01.Family.TwoQuery.Slate.Motion.High.Arc.Good.energy_eq
#print axioms PL01.Family.TwoQuery.Slate.Motion.High.Arc.Good.balanced
#print axioms PL01.Family.TwoQuery.Slate.Motion.High.Record.physical
#print axioms PL01.Family.TwoQuery.Slate.Motion.High.Reference.right
#print axioms PL01.Family.TwoQuery.Slate.Motion.High.upper_full
#print axioms PL01.Family.TwoQuery.Slate.Motion.High.complete
#print axioms PL01.Family.TwoQuery.Slate.Motion.High.minimax
#print axioms PL01.Family.TwoQuery.Slate.exact_all
#print axioms PL01.Family.TwoQuery.Slate.prescribed
#print axioms PL01.Family.TwoQuery.Slate.deterministic
#print axioms PL01.Family.TwoQuery.outside
#print axioms PL01.Family.TwoQuery.Covered.infinite
#print axioms PL01.Family.TwoQuery.by_rank
#print axioms PL01.Family.TwoQuery.Slate.Chart.envelope
#print axioms PL01.Family.TwoQuery.Slate.Chart.policy_deriv
#print axioms PL01.Family.TwoQuery.Slate.JoinHalf.nearby
#print axioms PL01.Family.TwoQuery.Slate.JoinTwo.value
#print axioms PL01.Family.TwoQuery.Slate.JoinTwo.price
#print axioms PL01.Family.TwoQuery.Slate.slope
#print axioms PL01.Family.TwoQuery.Slate.decreasing
#print axioms PL01.Family.TwoQuery.Slate.convex
#print axioms PL01.Family.TwoQuery.Slate.continuously_differentiable
#print axioms PL01.Family.TwoQuery.Slate.shape_of_value
#print axioms PL01.Family.TwoQuery.Pattern.variation
#print axioms PL01.Family.TwoQuery.Pattern.Fit.Stationary.compare
#print axioms PL01.Family.TwoQuery.Pattern.envelope_at
#print axioms PL01.Family.TwoQuery.Slate.Chart.Root.actual
#print axioms PL01.Family.TwoQuery.Slate.Delta.step_negative
#print axioms PL01.Family.TwoQuery.Slate.Upper.Start.solution
#print axioms PL01.Family.TwoQuery.Slate.Upper.Start.difference_zero
#print axioms PL01.Family.TwoQuery.Slate.Upper.step_positive
#print axioms PL01.Family.TwoQuery.Slate.first_shorter
#print axioms PL01.Family.TwoQuery.Slate.first_longer
#print axioms PL01.Family.TwoQuery.Slate.step_equal
#print axioms PL01.Family.TwoQuery.Slate.step_unique
#print axioms PL01.Family.TwoQuery.Slate.Patch.Tested.curvature
#print axioms PL01.Family.TwoQuery.Slate.CornerThreeD.bound
#print axioms PL01.Family.TwoQuery.Slate.CornerThreeG.bound
#print axioms PL01.Family.TwoQuery.Slate.CornerTwoG.bound
#print axioms PL01.Family.TwoQuery.Slate.CornerTwoB.bound
#print axioms PL01.Family.TwoQuery.Slate.CornerOneB.bound
#print axioms PL01.Family.TwoQuery.Slate.CornerOneA.bound
#print axioms PL01.Family.TwoQuery.Slate.first_jump
#print axioms PL01.Family.TwoQuery.Slate.second_jump
#print axioms PL01.Family.TwoQuery.Slate.Follows.contact
#print axioms PL01.Family.TwoQuery.Slate.Boundary.Key.fixed
#print axioms PL01.Family.TwoQuery.Slate.Boundary.flat
#print axioms PL01.Family.TwoQuery.Slate.Boundary.path_match
#print axioms PL01.Family.TwoQuery.Slate.Boundary.exact_rate
#print axioms PL01.Family.TwoQuery.Slate.Boundary.twice
#print axioms PL01.Family.TwoQuery.Slate.Boundary.at_third
#print axioms PL01.Family.TwoQuery.Slate.Boundary.no_third
#print axioms PL01.Family.TwoQuery.Slate.Profit.Partner.matching
#print axioms PL01.Family.TwoQuery.Slate.Profit.Partner.verdict
#print axioms PL01.Family.TwoQuery.Slate.Profit.transfer
#print axioms PL01.Family.TwoQuery.Slate.Profit.increasing
#print axioms PL01.Family.TwoQuery.Slate.Profit.decreasing
#print axioms PL01.Family.TwoQuery.Slate.Profit.peak_digits
#print axioms PL01.Family.TwoQuery.Slate.Profit.gain_digits
#print axioms PL01.Family.TwoQuery.Slate.Profit.high_bound
#print axioms PL01.Family.TwoQuery.Slate.Profit.maximum
#print axioms PL01.Family.TwoQuery.Slate.Profit.unique_peak
#print axioms PL01.Family.TwoQuery.Slate.Expansion.proved
#print axioms PL01.Family.TwoQuery.Slate.Expansion.junction
#print axioms PL01.Family.TwoQuery.Slate.Expansion.residual
#print axioms PL01.Family.TwoQuery.Slate.Expansion.track
#print axioms PL01.Family.TwoQuery.Slate.Expansion.actual
#print axioms PL01.Family.TwoQuery.Slate.Expansion.score_series
#print axioms PL01.Family.TwoQuery.Slate.Expansion.endpoint
#print axioms PL01.Family.TwoQuery.Slate.Expansion.relative
#print axioms PL01.Family.TwoQuery.Slate.Expansion.leading
#print axioms PL01.Family.TwoQuery.Slate.Expansion.step_expansion
#print axioms PL01.Family.TwoQuery.Slate.Expansion.retained_expansion
#print axioms PL01.Family.TwoQuery.Slate.Expansion.absolute
#print axioms PL01.Family.TwoQuery.Slate.Expansion.profile
#print axioms PL01.Family.TwoQuery.Physical.Class.upper
#print axioms PL01.Family.TwoQuery.Physical.transcript
#print axioms PL01.Family.TwoQuery.Physical.minimax
#print axioms PL01.Family.TwoQuery.Physical.at_one
#print axioms PL01.Family.TwoQuery.Physical.fair_coin
#print axioms PL01.Family.TwoQuery.Slate.Upper.Jacobian.jacobian
#print axioms PL01.Family.TwoQuery.Slate.Upper.Jacobian.determinant
#print axioms PL01.Family.TwoQuery.Slate.Decimals.matched
#print axioms PL01.Family.TwoQuery.Slate.Decimals.close_of_check
#print axioms PL01.Family.TwoQuery.Slate.Decimals.table
#print axioms PL01.Family.TwoQuery.Slate.Decimals.lipschitz
#print axioms PL01.Family.TwoQuery.Slate.Decimals.displacement
#print axioms PL01.Family.TwoQuery.Slate.Decimals.rounded
#print axioms PL01.Family.TwoQuery.Slate.Decimals.implementation
#print axioms PL01.Family.TwoQuery.Physical.Class.rounded
#print axioms PL01.Family.TwoQuery.Physical.Class.printed
#print axioms PL01.Family.TwoQuery.Physical.reference_methods
#print axioms PL01.Family.TwoQuery.Physical.strictly_better
#print axioms PL01.Family.TwoQuery.Physical.gain_pos
#print axioms PL01.Family.TwoQuery.Dual.Speed.differentiable_ae
#print axioms PL01.Family.TwoQuery.Dual.summable_ratios
#print axioms PL01.Family.TwoQuery.Dual.trajectory
#print axioms PL01.Family.TwoQuery.Dual.split_energy
#print axioms PL01.Family.TwoQuery.Dual.square_integrable
#print axioms PL01.Family.TwoQuery.Dual.full_le
#print axioms PL01.Family.TwoQuery.Dual.constant_full
#print axioms PL01.Family.TwoQuery.Dual.Certificate.with_square
#print axioms PL01.Family.TwoQuery.Dual.certified
#print axioms PL01.Family.TwoQuery.Dual.threshold
#print axioms PL01.Family.TwoQuery.Dual.repaired
#print axioms PL01.Family.TwoQuery.Dual.strict_failure
#print axioms PL01.Family.TwoQuery.Dual.original_iff
#print axioms PL01.Family.TwoQuery.Dual.at_half
#print axioms PL01.Family.TwoQuery.Dual.below_threshold
#print axioms PL01.Family.TwoQuery.Dual.unique_linear
#print axioms PL01.Family.TwoQuery.Dual.Certificate.upper
#print axioms PL01.Family.TwoQuery.Dual.Coin.implements
#print axioms PL01.Family.TwoQuery.Dual.Coin.probe
#print axioms PL01.Family.TwoQuery.Dual.Coin.joint
#print axioms PL01.Family.TwoQuery.Dual.Weight.monotone
#print axioms PL01.Family.TwoQuery.Dual.Balance.calibrate
#print axioms PL01.Family.TwoQuery.Dual.disappears
#print axioms PL01.Family.TwoQuery.Planar.Front.prelude
#print axioms PL01.Family.TwoQuery.Dual.Certificate.tangent
#print axioms PL01.Family.TwoQuery.Dual.stationary
