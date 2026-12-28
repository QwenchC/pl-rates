import Papers.LarkIntegral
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
lemma product_rule {o₁ : ℝ → ℝ} (hv : 0<v₁ s) (hd : HasDerivAt v₁ v' s)
    (hh : HasDerivAt f₁ h' s) (hk : HasDerivAt f₂ k' s)
    (hi : HasDerivAt (fun t => 1/(v₁ t)^2) J s)
    (he : HasDerivAt (fun t => Pattern.reach (v₁ t) (f₂ t)^2) 0 s)
    (ho : HasDerivAt o₁ a' s) (hp : HasDerivAt (fun t => o₁ t*f₁ t) b' s) :
    HasDerivAt (fun t => o₁ t*sag (v₁ t) (f₁ t) (f₂ t))
      (-a'*m₀ (v₁ s) (f₁ s) (f₂ s)+b'*m₁ (v₁ s) (f₁ s) (f₂ s)+
        o₁ s*m₂ (v₁ s) (f₁ s) (f₂ s)*J/2) s := by
  have h := sag_slope hv hd hh hk hi
    (show HasDerivAt (fun t => Pattern.reach (v₁ t) (f₂ t)^2) (2*0) s by simpa using he)
  rw [hp.unique (ho.mul hh)]
  convert! ho.mul h using 1
  rw [sag_eq]
  ring
end Variation

end PL01.Family.TwoQuery.Slate
