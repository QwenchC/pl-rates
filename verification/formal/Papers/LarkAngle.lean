import Papers.PetalStart
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {f₁ f₂ f₃ v₁ v₂ v₃ W₀ L₀ β₀ : ℝ → ℝ}
  {a' b' c' d' h' k' l' p' q' r' s' t' v' w' x' y' z' A' B' D H J T U Z : ℝ}

namespace Variation
lemma inv_square (hv : 0<v₁ s) (hd : HasDerivAt v₁ v' s) :
    HasDerivAt (fun u => 1/(v₁ u)^2) (-(2*v')/v₁ s^3) s := by
  have h := (hasDerivAt_const s (1:ℝ)).div (hd.pow 2) (pow_ne_zero _ hv.ne')
  convert! h using 1
  simp only [Pi.pow_apply]
  field_simp;ring

lemma angle_slope (hv : 0<v₁ s) (hd : HasDerivAt v₁ v' s)
    (hh : HasDerivAt f₁ h' s) (hk : HasDerivAt f₂ k' s)
    (hi : HasDerivAt (fun t => 1/(v₁ t)^2) J s) :
    HasDerivAt (fun t => Pattern.angle (v₁ t) (f₁ t) (f₂ t))
      (Pattern.reach (v₁ s) (f₁ s)^2*h'-Pattern.reach (v₁ s) (f₂ s)^2*k'-
        m₂ (v₁ s) (f₁ s) (f₂ s)*J) s := by
  have hh' := (Real.hasDerivAt_arctan _).comp s (hd.mul hh)
  have hk' := (Real.hasDerivAt_arctan _).comp s (hd.mul hk)
  have hdg := hd.mul (hh'.sub hk')
  rw [hi.unique (inv_square hv hd)]
  convert! hdg using 1
  have hp (t : ℝ) : Pattern.reach (v₁ s) t ^ 2=v₁ s^2/(1+(v₁ s*t)^2) := by
    rw [Pattern.reach,div_pow,Real.sq_sqrt (by positivity)]
  simp only [m₂,m₀,Pattern.angle,Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
  simp only [hp]
  field_simp
  ring
end Variation

end PL01.Family.TwoQuery.Slate
