import Papers.RiverScaled
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
open PL01.Family.TwoQuery.Dual
open Interp Planar
variable {a b c d e f h k l m p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {P T : Law a} {g : Data Space} {i : Fin 3}
variable {X Y : Fit}

theorem envelope_at {A B C D L M : ℝ → ℝ}
    (hA : HasDerivAt A a t) (hB : DifferentiableAt ℝ B t)
    (hC : DifferentiableAt ℝ C t) (hD : DifferentiableAt ℝ D t)
    (hL : DifferentiableAt ℝ L t) (hM : DifferentiableAt ℝ M t)
    (eA : A t=X.a) (eB : B t=X.Q) (eC : C t=X.d) (eD : D t=X.x)
    (eL : L t=X.R^2) (eM : M t=X.r^2)
    (h : ∀ᶠ v in 𝓝 t,slopeTest X (A v) (B v) (C v) (D v) (L v) (M v)≤0) :
    X.a*deriv B t*(X.R^2+X.a)+a*(X.dur₀+X.dur₁)=0 := by
  let f := fun v => slopeTest X (A v) (B v) (C v) (D v) (L v) (M v)
  have hh : f t=0 := by simp [f,slopeTest,eA,eB,eC,eD]
  have hm : IsLocalMax f t := by
    filter_upwards [h] with v hv
    change f v≤f t
    rw [hh];exact hv
  have h₁ := (hA.mul (hB.hasDerivAt.sub_const X.Q)).mul (hL.hasDerivAt.add hA)
  have h₂ := ((((hA.pow 2).const_mul 2).mul (hC.hasDerivAt.sub_const X.d)).mul_const X.u).mul
    (hD.hasDerivAt.sub_const X.x)
  have h₃ := (hA.const_sub X.a).mul ((hL.hasDerivAt.mul_const (volumeRate X.P)).add
    (hM.hasDerivAt.mul_const (volumeRate X.T)))
  have he := hm.hasDerivAt_eq_zero ((h₁.add h₂).sub h₃)
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,eA,eB,eC,eD,eL,eM,sub_self,
    mul_zero,zero_mul,zero_add,add_zero] at he
  rw [← X.timeP,← X.timeT]
  linear_combination (norm:=ring) he

end PL01.Family.TwoQuery.Pattern
