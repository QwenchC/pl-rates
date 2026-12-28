import Papers.ElderDerivative
import Papers.AsterDirections
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Dual
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open MeasureTheory Metric Interp
open scoped RealInnerProductSpace Interval
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R a t x y : ℝ} {X : ℝ → E} {d : Data E} {P T : Law a}

open PL01.Family.TwoQuery.Pattern
def SummableRatios (P : Law a) := ∀ j,Integrable (P.coefficient j) timeMeasure

lemma roll_summable {s r : ℝ} {U : Vec} {W : ℝ → Vec} {Ω : ℝ → ℝ} (H : Roll s r U W Ω)
    (ha : 0<a) : SummableRatios (H.law ha) := by
  intro i
  refine (pull H.pos ⟨H.start,H.sorted⟩ ((H.rate i).div_const a) ?_ ?_).1
  · intro u hu
    have he : (H.law ha).W i u=0 := (H.ramp i).empty hu.2
    rw [Gauge.coefficient,he,zero_div]
  intro u hu
  exact H.coefficient_eq ha i hu

lemma summable_ratios (B : Fit) : SummableRatios B.P ∧ SummableRatios B.T := by
  refine ⟨?_,roll_summable B.next.roll B.pos⟩
  by_cases h : B.g=0
  · rw [B.P_atom h]
    exact roll_summable (atom_roll B.gain) _
  rw [B.P_active h]
  exact roll_summable (B.active h).duo.roll _

lemma psi_derivative (H : SummableRatios P) :
    ∀ᵐ t ∂timeMeasure, ∀ j,HasDerivAt (fun u => P.ψ u j) (-P.coefficient j t) t := by
  apply ae_all_iff.mpr
  intro j
  have hi : IntervalIntegrable (P.coefficient j) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (H j)
  filter_upwards [Speed.inner_ae,ae_restrict_of_ae hi.ae_hasDerivAt_integral] with t ht hd
  have hu : t∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one];exact Ioo_subset_Icc_self ht
  apply (hd hu 1 right_mem_uIcc).neg.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht.2] with v hv
  rw [Gauge.ψ,Pi.neg_apply,← intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le (le_of_lt (show v<1 from hv))]

end PL01.Family.TwoQuery.Dual
