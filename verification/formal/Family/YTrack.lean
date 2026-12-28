import Family.YRoot
/-! Continuity of the critical step, amplitude and turning angle along parameter paths. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
def crossingCos (κ : Param) (z : ℝ) :=
  cos (angle κ z (root κ z)+arctan z)

namespace Track
variable {K : ℝ → Param} {S : Set ℝ} {Z : ℝ → ℝ} (D : Track K S)
include D

lemma crad (hz : ContinuousOn Z S) :
    ContinuousOn (fun h => radius (K h) (Z h)) S :=
  (D.cb.add (hz.pow 2)).sqrt

lemma crho (hz : ContinuousOn Z S) (hz0 : ∀ h∈S,0≤Z h) :
    ContinuousOn (fun h => rho (K h) (Z h)) S :=
  (D.crad hz).div (D.crad (D.root_path hz hz0)) fun _ _ => (radius_pos ..).ne'

lemma turn (hz : ContinuousOn Z S) (hz0 : ∀ h∈S,0≤Z h) :
    ContinuousOn (fun h => crossingCos (K h) (Z h)) S :=
  (continuous_cos.comp_continuousOn ((D.ca_angle hz (D.root_path hz hz0)).add
    (continuous_arctan.comp_continuousOn hz)))

lemma span (hz : ContinuousOn Z S) (hz0 : ∀ h∈S,0≤Z h) :
    ContinuousOn (fun h => critical (K h) (Z h)) S := by
  have hv := D.root_path hz hz0
  rcases D.side with hm|hm
  · have ha := D.ca
    have hs : ContinuousOn (fun h => convexD (K h) (Z h) (root (K h) (Z h))) S := by
      have hc (h : ℝ) : 0<(K h).a := (K h).ha
      unfold convexD
      fun_prop (disch:=intro x _;have := hc x;positivity)
    apply hs.congr
    intro h hh
    simp only [critical,ite_eq_left (hm h hh)]
  have hu : Continuous M := by unfold M;fun_prop
  have kt := hu.comp_continuousOn (D.ct hz hv)
  have hk := ((D.cn.mul (D.crho hz hz0)).mul kt).div (hu.comp_continuousOn hz)
    (fun _ _ => (Mpos _).ne')
  apply ((hk.sub continuousOn_const).div D.cm hm).congr
  intro h hh
  simp only [critical,ite_eq_right (hm h hh)]
  rfl

lemma span_at (hz : 0≤z) :
    ContinuousOn (fun h => critical (K h) z) S :=
  D.span continuousOn_const fun _ _ => hz

end Track
end Relative
end PL01.Family
