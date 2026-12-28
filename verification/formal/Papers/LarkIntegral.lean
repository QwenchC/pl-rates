import Papers.LarkAngle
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
lemma sag_slope (hv : 0<v₁ s) (hd : HasDerivAt v₁ v' s)
    (hh : HasDerivAt f₁ h' s) (hk : HasDerivAt f₂ k' s)
    (hi : HasDerivAt (fun t => 1/(v₁ t)^2) J s)
    (he : HasDerivAt (fun t => Pattern.reach (v₁ t) (f₂ t)^2) (2*U) s) :
    HasDerivAt (fun t => sag (v₁ t) (f₁ t) (f₂ t))
      (m₁ (v₁ s) (f₁ s) (f₂ s)*h'+m₂ (v₁ s) (f₁ s) (f₂ s)*J/2+
        (f₁ s-f₂ s)*U) s := by
  have hA := angle_slope hv hd hh hk hi
  have h := (((hh.sub hk).mul he).sub hA).div_const (2:ℝ)
  convert! h using 1
  simp only [m₁,Pi.sub_apply]
  ring

lemma gap_slope (hv : 0<v₁ s) (hp : 0<f₁ s) (hd : HasDerivAt v₁ v' s)
    (hh : HasDerivAt f₁ h' s) (hk : HasDerivAt f₂ k' s)
    (hi : HasDerivAt (fun t => 1/(v₁ t)^2) J s)
    (he : HasDerivAt (fun t => Pattern.reach (v₁ t) (f₂ t)^2) (2*U) s) :
    HasDerivAt (fun t => Pattern.gap (v₁ t) (f₁ t) (f₂ t))
      (m₀ (v₁ s) (f₁ s) (f₂ s)*h'/(f₁ s)^2+m₂ (v₁ s) (f₁ s) (f₂ s)*J/(2*f₁ s)+
        (f₁ s-f₂ s)*U/(f₁ s)) s := by
  have h := (sag_slope hv hd hh hk hi he).div hh hp.ne'
  convert! h using 1
  rw [sag_eq]
  field_simp;ring
end Variation

end PL01.Family.TwoQuery.Slate
