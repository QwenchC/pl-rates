import Papers.ElderWeights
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

/-- Error energy in the normalized time coordinate of the two paths. -/
def squareError (P : Law a) (d : Data E) (X : ℝ → E) (t : ℝ) :=
  a/2*P.ω t*‖deriv (P.err d X) t‖^2

lemma trajectory (H : Speed R X) (hp : SummableRatios P) (d : Data E) :
    ∀ᵐ t ∂timeMeasure,HasDerivAt (P.err d X)
      ((a*P.ω t)⁻¹ • P.drift d t-deriv X t) t := by
  filter_upwards [H.differentiable_ae,psi_derivative hp] with t hv ht
  have he : (∑ j,(-P.coefficient j t) • (d j).g)= -((a*P.ω t)⁻¹ • P.drift d t) := by
    simp only [neg_smul,Finset.sum_neg_distrib,Gauge.drift,combine,Finset.smul_sum,
      Gauge.coefficient,smul_smul,div_eq_inv_mul]
  unfold Gauge.err
  have hk : HasDerivAt (fun u => ∑ j,P.ψ u j • (d j).g)
      (∑ j,(-P.coefficient j t) • (d j).g) t := by
    convert! (HasDerivAt.sum (u:=Finset.univ) (fun j _ => (ht j).smul_const (d j).g)) using 1
  rw [he] at hk
  convert! (hv.hasDerivAt.const_sub (X 1)).sub hk using 1
  abel

theorem split_energy (H : Speed R X) (hp : SummableRatios P) (ha : 0<a)
    (d : Data E) (A : ℝ) :
    ∀ᵐ t ∂timeMeasure, P.rest d A X t=squareError P d X t+P.ω t*(A-a*‖deriv X t‖^2/2) := by
  filter_upwards [trajectory H hp d,H.differentiable_ae,P.omega_pos] with t he ht hω
  rw [squareError,he.deriv,norm_sub_rev]
  rcases hω.1.eq_or_lt with hw|hw
  · have hz : ∀j,P.W j t=0 := hω.2 hw.symm
    simp [Gauge.rest,Gauge.quadratic,Gauge.power,← hw,hz]
  exact P.at_velocity d ha hw ht.hasDerivAt A

theorem square_integrable (H : Speed R X) (hp : SummableRatios P) (ha : 0<a)
    (d : Data E) : Integrable (squareError P d X) timeMeasure := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hm : Measurable (fun t => ‖deriv (P.err d X) t‖^2) :=
    (measurable_deriv _).norm.pow_const _
  have hb := P.rest_int d H (a*R^2/2)
  apply hb.mono' (((aemeasurable_const.mul P.omega_int.aemeasurable).mul
    hm.aemeasurable).aestronglyMeasurable)
  filter_upwards [split_energy H hp ha d (a*R^2/2),P.omega_pos,Speed.inner_ae] with t he hw ht
  change ‖squareError P d X t‖≤P.rest d (a*R^2/2) X t
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤ squareError P d X t from
    mul_nonneg (mul_nonneg (by positivity) hw.1) (sq_nonneg _)),he]
  exact le_add_of_nonneg_right (mul_nonneg hw.1 (sub_nonneg.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (H.deriv_le ht) _) ha.le) two_pos.le)))

end PL01.Family.TwoQuery.Dual
