import Papers.ArcSite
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

def axial := numerator κ' O.ref O.outAng
def normalizer := denominator κ' O.ref O.outAng

include O in
lemma lam_eq : lam κ'=lam κ := by
  have hb := O.L.pos
  have ha := κ.Apos
  rw [lam,lam,O.L.m,show κ'.A=b*κ.A by rw [Param.A,O.L.m,O.L.a,Param.A,mul_add]]
  field_simp

lemma normal_val :
    lam κ'*O.normalizer=κ'.m*(d+e*r) := by
  rw [normalizer,den_end,O.B_fin,O.U_fin,O.out_sin,O.out_cos]
  have hm := Mpos O.C.z
  field_simp
  have h1 := O.eq_a
  have h2 := O.eq_b
  have hs : (O.σ-e*O.C.z)^2+(e+O.σ*O.C.z)^2=M O.C.z^2 := by
    linear_combination (1+O.C.z^2)*O.sumsq - Msq O.C.z
  unfold k at h1 h2
  linear_combination (1+κ'.m*d)*hs - (O.σ-e*O.C.z)*h2 - (e+O.σ*O.C.z)*h1 -
    κ'.m*r*e*Msq O.C.z

lemma axial_val : lam κ'*O.axial=κ'.m*(r*O.σ) := by
  rw [axial,num_end,O.B_fin,O.U_fin,O.out_sin,O.out_cos]
  have hm := Mpos O.C.z
  field_simp
  linear_combination (e+O.σ*O.C.z)*O.eq_b - (O.σ-e*O.C.z)*O.eq_a -
    κ'.m*r*O.σ*Msq O.C.z

lemma actual_N (hm : 0<κ.m) : O.axial=κ'.A*(r*O.σ) := by
  apply mul_left_cancel₀ (O.wing hm).pos.ne'
  rw [O.axial_val,← mul_assoc (lam κ'),lam,div_mul_cancel₀ _ κ'.Apos.ne']

lemma actual_D (hm : 0<κ.m) : O.normalizer=κ'.A*(d+e*r) := by
  apply mul_left_cancel₀ (O.wing hm).pos.ne'
  rw [O.normal_val,← mul_assoc (lam κ'),lam,div_mul_cancel₀ _ κ'.Apos.ne']

lemma D_pos (hm : 0<κ.m) : 0<O.normalizer :=
  (O.actual_D hm).symm ▸ mul_pos κ'.Apos O.α_pos
lemma ratio_D (hm : 0<κ.m) : O.c=O.axial/O.normalizer := by
  rw [O.actual_N hm,O.actual_D hm,mul_div_mul_left _ _ κ'.Apos.ne'];rfl

end Orbit

end Relative.ScalePath
end PL01.Family
