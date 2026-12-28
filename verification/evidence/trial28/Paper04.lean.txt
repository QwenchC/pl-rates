import Family.Quad
import Family.Scalar
import Family.SuperBand
import Family.PGPlateauGap
import Family.PGManyBound
import Papers.OuterOpt
import Papers.FanRepeat
import Papers.SignFinal
import Papers.ContactAttain
import Papers.ModeJoin
import Papers.ReturnSharp
import Papers.MirrorCap
import Papers.WeaveSharp
import Papers.BankService
import Papers.BankSharp
import Papers.ReedSharp
import Papers.JuncoResult
import Papers.KerriaMain
/-! Proximal gradient. Dependency checks below include every declaration cited in the paper index. -/
#print axioms PL01.Family.PG.Outer.strong
#print axioms PL01.Family.PG.Outer.unit
#print axioms PL01.Family.PG.Outer.ends
#print axioms PL01.Family.PG.Fan.Motion.FanLaw.all
#print axioms PL01.Family.PG.Fan.Motion.Similar.horizons
#print axioms PL01.Family.PG.Polys.polynomial_signs
#print axioms PL01.Family.PG.Transfer.Frame.Join.crest
#print axioms PL01.Family.PG.Transfer.Frame.Join.unique_best
#print axioms PL01.Family.PG.Transfer.Frame.Join.strict_amp
#print axioms PL01.Family.PG.Transfer.Frame.Join.middle_lower
#print axioms PL01.Family.PG.Transfer.Frame.Join.all_lower
#print axioms PL01.Family.PG.Transfer.Frame.Join.all_sharp
#print axioms PL01.Family.PG.Action.Model.Sweep.singular
#print axioms PL01.Family.PG.Action.Radial.upper
#print axioms PL01.Family.PG.Action.Line.upper
#print axioms PL01.Family.PG.Action.Modes.Round.upper
#print axioms PL01.Family.PG.Action.Modes.Flat.upper
#print axioms PL01.Family.PG.Transfer.Seed.Radial.upper
#print axioms PL01.Family.PG.Transfer.Seed.Straight.upper
#print axioms PL01.Family.PG.Transfer.upper_closed
#print axioms PL01.Family.PG.Transfer.Frame.Join.sharp
#print axioms PL01.Family.PG.Transfer.Frame.Join.full
#print axioms PL01.Family.PG.Transfer.Seed.Bend.radial
#print axioms PL01.Family.PG.Transfer.Seed.Bend.line
#print axioms PL01.Family.PG.Transfer.Frame.Spot.corner
#print axioms PL01.Family.PG.Transfer.Frame.Spot.signs
#print axioms PL01.Family.PG.Transfer.Seed.Radial.of_ric
#print axioms PL01.Family.PG.Transfer.Seed.Straight.of_ric
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.cap
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.envelope
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.positive
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.nn
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.ode
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Forms.cover
#print axioms PL01.Family.PG.Transfer.Domain.sharp_low
#print axioms PL01.Family.PG.Transfer.Frame.Join.sharp_low
#print axioms PL01.Family.PG.Transfer.Frame.Join.sharp_except_high
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.region
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Weave.radial_weight
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Weave.straight_weight
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Weave.Scope.interior
#print axioms PL01.Family.PG.Action.Modes.Round.backed
#print axioms PL01.Family.PG.Action.Modes.Flat.backed
#print axioms PL01.Family.PG.Transfer.Seed.Bank.travel
#print axioms PL01.Family.PG.Transfer.Seed.Bank.height_bound
#print axioms PL01.Family.PG.Transfer.Seed.Bank.ratio_bound
#print axioms PL01.Family.PG.Transfer.Seed.Bank.cap_small
#print axioms PL01.Family.PG.Transfer.Seed.Bank.cap_large
#print axioms PL01.Family.PG.Transfer.Seed.Bank.large_fee
#print axioms PL01.Family.PG.Transfer.Seed.Bank.integrate
#print axioms PL01.Family.PG.Transfer.Seed.Bank.line_budget
#print axioms PL01.Family.PG.Transfer.Seed.Bank.round_budget
#print axioms PL01.Family.PG.Transfer.Frame.Spot.high_signs
#print axioms PL01.Family.PG.Transfer.Frame.Join.sharp_all
#print axioms PL01.Family.PG.Transfer.Domain.sharp_all
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Reed.ready
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Reed.riccati
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Reed.normalize
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Reed.backward_solution
#print axioms PL01.Family.PG.Transfer.Seed.Mirror.Reed.both_radial
#print axioms PL01.Family.PG.Transfer.Frame.Spot.low_signs
#print axioms PL01.Family.PG.Transfer.Frame.Join.all_checks
#print axioms PL01.Family.PG.Transfer.Frame.Join.sharp_by_checks
#print axioms PL01.Family.PG.Transfer.Columns.First.bounds
#print axioms PL01.Family.PG.Transfer.Columns.First.solves
#print axioms PL01.Family.PG.Transfer.Columns.First.evaluated
#print axioms PL01.Family.PG.Transfer.Columns.enclosure
#print axioms PL01.Family.PG.Transfer.Columns.Record.correct
#print axioms PL01.Family.PG.Transfer.Columns.verified
#print axioms PL01.Family.PG.Transfer.Columns.entries
#print axioms PL01.Family.PG.Transfer.Columns.Fixed.example_value
#print axioms PL01.Family.PG.Transfer.Columns.fixed_gap
#print axioms PL01.Family.PG.Transfer.Columns.conventional
#print axioms PL01.Family.PG.example_ratio
#print axioms PL01.Family.PG.Crossing.quadratic
#print axioms PL01.Family.PG.Transfer.Columns.use_opt
#print axioms PL01.Family.PG.Transfer.Columns.quadratic_opt
#print axioms PL01.Family.PG.Transfer.Columns.quadratic_bound
#print axioms PL01.Family.PG.Transfer.Columns.entire_table
#print axioms PL01.Family.PG.Transfer.Columns.Best.unique
#print axioms PL01.Family.PG.Transfer.Columns.at_two_thirds
#print axioms PL01.Family.PG.Split.well_defined
#print axioms PL01.Family.PG.Split.target
#print axioms PL01.Family.PG.Split.stationary
#print axioms PL01.Family.PG.Split.raise_parameter
#print axioms PL01.Family.PG.same_parameter
#print axioms PL01.Family.PG.Outer.maximum
#print axioms PL01.Family.PG.Outer.schedule
#print axioms PL01.Family.PG.SharpBand.iterate
#print axioms PL01.Family.PG.middle_theorem
#print axioms PL01.Family.PG.Transfer.Frame.Join.coordinate_strict
#print axioms PL01.Family.PG.Transfer.Frame.Join.coordinate_ct
#print axioms PL01.Family.PG.Transfer.Frame.Join.coordinate_end
#print axioms PL01.Family.PG.Transfer.Frame.Join.coordinate_radial
#print axioms PL01.Family.PG.Transfer.Frame.Join.coordinate_straight
#print axioms PL01.Family.PG.Transfer.Frame.Join.coordinate_best
#print axioms PL01.Family.PG.Transfer.Frame.Join.unique_peak
#print axioms PL01.Family.PG.Transfer.Frame.Join.at_peak
#print axioms PL01.Family.PG.Transfer.Frame.junction
#print axioms PL01.Family.PG.Transfer.Frame.Join.radial_increasing
#print axioms PL01.Family.PG.Transfer.Frame.Join.line_decreasing
#print axioms PL01.Family.PG.Outer.strong_opt
#print axioms PL01.Family.PG.Outer.unit_opt
#print axioms PL01.Family.PG.Split.Data.envelope
#print axioms PL01.Family.PG.Fan.Motion.FanLaw.two
#print axioms PL01.Family.PG.Fan.Motion.FanLaw.pair
#print axioms PL01.Family.PG.Transfer.Frame.Spot.radial_change
#print axioms PL01.Family.PG.Transfer.Frame.Spot.straight_change
#print axioms PL01.Family.PG.Transfer.Change.derive
#print axioms PL01.Family.PG.Transfer.Change.derive_neg
#print axioms PL01.Family.PG.Transfer.Frame.Join.slopes
