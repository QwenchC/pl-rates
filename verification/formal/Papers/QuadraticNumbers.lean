import Papers.RateNumbers
/-! Elementary arithmetic over the real algebraic numbers. Quadratics include the linear degeneracy. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

lemma alg_div (h : IsAlgebraic ℚ x) (k : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x/y) := by
  rw [div_eq_mul_inv];exact h.mul k.inv

lemma alg_two : IsAlgebraic ℚ (2:ℝ) := by simpa using (isAlgebraic_natCast (R:=ℚ) 2 (A:=ℝ))

lemma alg_sqrt (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (√x) := by
  rcases le_total 0 x with k|k
  · exact IsAlgebraic.of_pow (n:=2) (by decide) (by rwa [Real.sq_sqrt k])
  rw [sqrt_eq_zero_of_nonpos k];exact isAlgebraic_zero

lemma linear (a b : ℝ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (e : a*x+b=0) (h : a≠0 ∨ b≠0) : IsAlgebraic ℚ x := by
  have hp : a≠0 := by
    rintro rfl
    simp at h e;contradiction
  have he : x= -b/a := (eq_div_iff hp).mpr (by linarith)
  rw [he];exact alg_div hb.neg ha

lemma quadratic (a b c : ℝ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hc : IsAlgebraic ℚ c) (e : a*x^2+b*x+c=0) (h : a≠0 ∨ b≠0 ∨ c≠0) :
    IsAlgebraic ℚ x := by
  by_cases hp : a=0
  · exact linear b c hb hc (by simpa [hp] using e) (h.resolve_left (not_not.mpr hp))
  have he : (2*a*x+b)^2=b^2-2*2*a*c := by linear_combination 4*a*e
  have hf : IsAlgebraic ℚ (2*a*x+b) :=
    IsAlgebraic.of_pow (n:=2) (by decide) (by rw [he];exact (hb.pow _).sub (((alg_two.mul alg_two).mul ha).mul hc))
  exact linear (2*a) (b-(2*a*x+b)) (alg_two.mul ha) (hb.sub hf) (by ring)
    (.inl (mul_ne_zero two_ne_zero hp))

lemma exchange (h : x≠0) (e : x*y=z) (hx : IsAlgebraic ℚ x) (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ y := by
  have hh : y=z/x := (eq_div_iff h).mpr (by rw [mul_comm,e])
  rw [hh];exact alg_div hz hx

lemma alg_of_real (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x:ℂ) :=
  IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ) h

end PL01.Family.RealSigns.Rates
