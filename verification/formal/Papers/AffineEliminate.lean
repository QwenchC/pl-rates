import Papers.QuadraticNumbers
/-! The critical-branch elimination cannot become an identity, even when the leading coefficient vanishes. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

lemma paired (hr : IsAlgebraic ℚ r) (hc : IsAlgebraic ℚ c)
    (hc' : c≠0) (h1 : z^2=r*v^2-c) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (h2 : z*v=a*v^2+b) : IsAlgebraic ℚ z ∧ IsAlgebraic ℚ v := by
  have hv : IsAlgebraic ℚ (v^2) := by
    refine quadratic (r-a^2) (-c-2*a*b) (-(b^2))
      (hr.sub (ha.pow 2)) (hc.neg.sub ((alg_two.mul ha).mul hb)) (hb.pow 2).neg ?_ ?_
    · have hw := congrArg (· ^ 2) h2
      simp only [mul_pow] at hw
      rw [h1] at hw
      linarith
    by_cases he : b=0
    · exact .inr (.inl (by simp [he,hc']))
    exact .inr (.inr (neg_ne_zero.mpr (pow_ne_zero _ he)))
  exact ⟨IsAlgebraic.of_pow (n:=2) (by decide) (by rw [h1];exact (hr.mul hv).sub hc),
    IsAlgebraic.of_pow (by decide) hv⟩

lemma ratio_pair (κ : Param) (z : ℝ) :
    z^2=rho κ z^2*root κ z^2-κ.b*(1-rho κ z^2) := by
  have h := κ.bpos
  rw [rho,ratio_sq]
  field_simp;ring

lemma flat_pair (hm : κ.m=0) (z : ℝ) :
    z*root κ z=critical κ z*root κ z^2+
      (critical κ z+1-(1/rho κ z^2-1)/(2*κ.a)) := by
  have h := κ.ha
  rw [rho,ratio_sq,(Param.zero_m hm).1,critical,ite_eq_left hm,convexD]
  field_simp;ring

lemma mixed_pair (hm : κ.m≠0) (z : ℝ) :
    let r := rho κ z^2
    let k := critK κ z^2
    let c := κ.b*(1-r)
    z*root κ z=((k*r-r*(1+κ.m^2*r))/(2*r*κ.m))*root κ z^2+
      (k*(1-c)-r*(κ.n^2-κ.m^2*c))/(2*r*κ.m) := by
  have hr := rho_pos κ z
  have hv := (eq_div_iff (by positivity : 1+z^2≠0)).mp (critK_sq κ z)
  unfold den at hv
  dsimp only
  field_simp
  linear_combination -hv + (critK κ z^2-rho κ z^2*κ.m^2)*ratio_pair κ z

end PL01.Family.RealSigns.Rates
