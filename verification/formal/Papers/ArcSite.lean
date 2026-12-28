import Papers.MomentBound
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param}
open Threshold

namespace Orbit
variable (O : Orbit κ κ' b d r h e)

def ref := arctan O.C.z
def outAng := O.C.sumAng-O.ref

lemma ref_pos : 0<O.ref := arctan_pos.mpr O.hz
lemma out_eq : O.outAng=Family.angle κ' O.C.z O.C.v := by
  rw [outAng,ref,Pattern.sumAng,add_sub_cancel_right]
lemma ref_half : O.ref<O.C.sumAng/2 := by
  have ht := O.C.angle_gt
  rw [ref,Pattern.sumAng]
  linarith only [ht]
lemma wing (hm : 0<κ.m) : Wing O.C.sumAng O.ref κ' :=
  ⟨O.range,O.ref_pos,O.ref_half,by rw [O.L.m];exact mul_pos O.L.pos hm⟩
lemma ref_cos : cos O.ref=1/M O.C.z := cos_arctan _
lemma ref_sin : sin O.ref=O.C.z/M O.C.z := sin_arctan _
lemma ref_tan : sin O.ref=O.C.z*cos O.ref := by rw [O.ref_cos,O.ref_sin,mul_one_div]
lemma out_cos : cos O.outAng=(e+O.σ*O.C.z)/M O.C.z := by
  rw [O.out_eq,← O.cos_id,mul_div_cancel_left₀ _ (Mpos _).ne']
lemma out_sin : sin O.outAng=(O.σ-e*O.C.z)/M O.C.z := by
  rw [O.out_eq,← O.sin_id,mul_div_cancel_left₀ _ (Mpos _).ne']
lemma U_fin : U κ' O.ref O.outAng=r/M O.C.z := by
  have hv := O.C.ratio_rot.trans O.last
  rw [U,ref_sin,ref_cos,show O.outAng-O.ref=O.C.turn by rw [O.out_eq];rfl]
  linear_combination (1/M O.C.z)*hv

lemma identity_rot (z v a : ℝ) (ha : 0<a) :
    let t := arctan (v/a)-arctan (z/a)
    z*cos t+a*sin t=v*(cos t-z/a*sin t) := by
  dsimp only
  rw [cos_sub,sin_sub,sin_arctan,sin_arctan,cos_arctan,cos_arctan]
  have h1 := Mpos (v/a)
  have h2 := Mpos (z/a)
  unfold M at *
  field_simp
  ring

lemma B_fin : Threshold.B κ' O.ref O.outAng=O.C.v*(r/M O.C.z) := by
  have he : (O.outAng-O.ref)/κ'.K=arctan (O.C.v/κ'.K)-arctan (O.C.z/κ'.K) := by
    rw [O.out_eq,ref,Family.angle,add_sub_cancel_left,mul_div_cancel_left₀ _ κ'.Kpos.ne']
  rw [← O.U_fin,Threshold.B,U,he,O.ref_cos,O.ref_sin]
  have h := identity_rot O.C.z O.C.v κ'.K κ'.Kpos
  dsimp only at h
  linear_combination (1/M O.C.z)*h

end Orbit

end Relative.ScalePath
end PL01.Family
