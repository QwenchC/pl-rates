import Papers.OpalRates
import Papers.OpalPlace3
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}

variable {Z : ℝ}
lemma arc_small (h : |x|<1) : arctan x=x-x^3*realPhi 1 (x^2) := arctan_real x h
def zig (w D h k : ℝ) := w*D/(1+w^2*h*k)
def turnA (e w Z : ℝ) := w*Z*(1-(e*Z)^2*realPhi 1 ((e*Z)^2))
def turnI (e w D Z k r2 : ℝ) :=
  (e*w*Z^3*realPhi 1 ((e*Z)^2)+D*Z*w*k*r2)/2

lemma angle_scaled (hw : 0<w) (hh : 0≤h) (hk : 0≤k) (hd : h-k=e*d)
    (he : Z=zig w d h k) (ha : |e*Z|<1) :
    Pattern.angle w h k=e*turnA e w Z := by
  rw [angle_single hw hh hk,ang,hd,show w*(e*d)/(1+k*(h*(w*w)))=e*Z by rw [he,zig];ring,
    arc_small ha,turnA]
  ring
lemma diff_scaled (hw : 0<w) (hd : h-k=e*d) :
    m₁ w h k=e*(d*(h+k)*Pattern.reach w k^2*Pattern.reach w h^2/2) := by
  rw [m₁,reach_sq hw,reach_sq hw]
  field_simp
  linear_combination (norm:=ring) (h+k)*w^2*hd
lemma rect_scaled (hw : 0<w) (hh : 0≤h) (hk : 0≤k) (hd : h-k=e*d)
    (he : Z=zig w d h k) :
    d*Pattern.reach w k^2-w*Z=e*d*Z*w*k*Pattern.reach w k^2 := by
  rw [he,zig,reach_sq hw]
  field_simp
  linear_combination (norm:=ring) d*w^2*k*hd
lemma sag_scaled (hw : 0<w) (hh : 0≤h) (hk : 0≤k) (hd : h-k=e*d)
    (he : Z=zig w d h k) (ha : |e*Z|<1) :
    sag w h k=e^2*turnI e w d Z k (Pattern.reach w k^2) := by
  rw [sag,hd,angle_scaled hw hh hk hd he ha,turnI,turnA]
  linear_combination (norm:=ring) (e/2)*rect_scaled hw hh hk hd he

end PL01.Family.TwoQuery.Slate
