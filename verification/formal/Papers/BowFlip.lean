import Papers.BowIn
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

open Choice
def μ (w t : ℝ) := e*O.ξ D w t+O.σ*O.υ D w t
def ν (w t : ℝ) := e*O.υ D w t-O.σ*O.ξ D w t
def rev (w t : ℝ) := O.C.sumAng-O.C.ang w t

lemma rev_speed (hw : 0<w) (ht : t ∈ Icc 0 (O.C.time w)) :
    cos (O.rev w t) ∈ Ioc 0 (1/M O.C.z) := by
  have ha := O.C.ang_mem hw ht
  apply O.angle_range
  rw [rev,Pattern.sumAng]
  constructor <;> linarith only [ha.1,ha.2]

lemma μder (hw : 0<w) (ht : t∈Ioo 0 (O.C.time w)) :
    HasDerivAt (O.μ D w) (cos (O.rev w t)) t := by
  have hp := O.ξder D hw ht
  have hu := O.C.Xder D hw (Ioo_subset_Ioc_self ht)
  rw [rev,cos_sub,O.angle]
  exact (hp.const_mul e).add (hu.const_mul _)
lemma νder (hw : 0<w) (ht : t∈Ioo 0 (O.C.time w)) :
    HasDerivAt (O.ν D w) (-sin (O.rev w t)) t := by
  have hp := O.ξder D hw ht
  have hu := O.C.Xder D hw (Ioo_subset_Ioc_self ht)
  rw [rev,sin_sub,O.angle,neg_sub]
  exact (hu.const_mul e).sub (hp.const_mul _)

def fromRight (hw : 0<w) : Bow (O.C.time w) (O.curv w) where
  x := O.μ D w
  y := O.ν D w
  v t := cos (O.rev w t)
  ratio t := -sin (O.rev w t)/cos (O.rev w t)
  xpos := O.C.time_pos hw
  slope := O.curv_pos hw
  cx := (continuousOn_const.mul (O.ξcont D hw)).add (continuousOn_const.mul (O.C.X_cont D hw))
  cy := (continuousOn_const.mul (O.C.X_cont D hw)).sub (continuousOn_const.mul (O.ξcont D hw))
  cr := by
    have hu : ContinuousOn (O.rev w) (Icc 0 (O.C.time w)) :=
      continuousOn_const.sub (O.trigCont hw)
    exact (Real.continuous_sin.comp_continuousOn hu).neg.div
      (Real.continuous_cos.comp_continuousOn hu) (fun _ ht => (O.rev_speed hw ht).1.ne')
  vx _ ht := (O.rev_speed hw (Ioo_subset_Icc_self ht)).1
  xd _ := O.μder D hw
  yd _ ht := by
    rw [mul_div_cancel₀ _ (O.rev_speed hw (Ioo_subset_Icc_self ht)).1.ne']
    exact O.νder D hw ht
  rd t ht := by
    have h := O.rev_speed hw (Ioo_subset_Icc_self ht)
    refine ⟨_,O.accel hw ht h.1 h.2,?_⟩
    have hd := (O.C.ang_der hw (Ioo_subset_Ioc_self ht)).const_sub O.C.sumAng
    convert hd.sin.neg.div hd.cos h.1.ne' using 1 <;> try rfl
    simp only [Pi.neg_apply]
    congr 1
    linear_combination -(κ'.A/O.C.B w t) * Real.sin_sq_add_cos_sq (O.C.sumAng-O.C.ang w t)

lemma rightSlope (hw : 0<w) :
    (O.fromRight D hw).ratio (O.C.time w)= -O.C.z := by
  change -sin (O.rev w (O.C.time w))/cos (O.rev w (O.C.time w))=_
  rw [rev,O.C.ang_end hw,Pattern.sumAng,add_sub_cancel_left,sin_arctan,cos_arctan]
  field_simp

end Orbit

end Relative.ScalePath
end PL01.Family
