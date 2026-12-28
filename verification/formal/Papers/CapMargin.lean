import Papers.CapAngle
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

lemma Region.margin (H : Region θ) (hu : u∈Icc 0 (θ/2)) : 0<C θ*cos u-sin u := by
  have h : θ/2≤π/2 := (half_lt_self H.pos).le.trans H.2
  have h1 := cos_le_cos_of_nonneg_of_le_pi hu.1 (h.trans (by linarith [pi_pos])) hu.2
  have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1,pi_pos]) h hu.2
  exact H.half_angle.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left h1 H.cpos.le) h2)

lemma Region.growth (H : Region θ) (hu : θ/2≤u) : sin u-C θ*cos u ≤ 2*(u-θ/2) := by
  have he := increasing (g:=fun t => 2*t+C θ*cos t-sin t)
    (g':=fun t => 2*1+C θ*(-sin t)-cos t) hu
    (fun t _ => (((hasDerivAt_id' t).const_mul 2).add
      ((hasDerivAt_cos t).const_mul (C θ))).sub (hasDerivAt_sin t))
    (fun t _ => by
      have h : (C θ*sin t+cos t)^2≤C θ^2+1 := by
        linarith only [sq_nonneg (C θ*cos t-sin t),
          congrArg (fun a => (C θ^2+1)*a) (sin_sq_add_cos_sq t)]
      nlinarith only [h,H.norm])
  linarith only [he,H.half_angle]

structure Zone (θ t : ℝ) : Prop where
  H : Region θ
  ht : 0<t
  ht' : t<1/2

namespace Zone
variable (A : Zone θ t)
include A
lemma X : θ*t∈Ioo 0 (θ/2) := ⟨mul_pos A.H.pos A.ht,by
  linarith only [mul_lt_mul_of_pos_left A.ht' A.H.pos]⟩
lemma Y : θ*(1-t)∈Ioo 0 θ := ⟨mul_pos A.H.pos (by linarith [A.ht']),
  mul_lt_of_lt_one_right A.H.pos (by linarith [A.ht])⟩
lemma T : θ*(1-2*t)∈Ioo 0 θ := ⟨mul_pos A.H.pos (by linarith [A.ht']),
  mul_lt_of_lt_one_right A.H.pos (by linarith [A.ht])⟩
lemma X_lt : θ*t<θ := A.X.2.trans (half_lt_self A.H.pos)
lemma plus : θ*(1+t)∈Ioo 0 π := by
  rw [mul_add,mul_one];constructor <;> linarith only [A.H.pos,A.X.1,A.X.2,A.H.2,pi_pos]
lemma X_s : 0 < sin (θ*t) := sin_pos_of_pos_of_lt_pi A.X.1 (A.X_lt.trans A.H.lt)
lemma X_c : 0 < cos (θ*t) :=
  cos_pos_of_mem_Ioo ⟨by linarith [A.X.1,pi_pos],A.X_lt.trans_le A.H.2⟩
lemma X_sq : (θ*t)^2<5/2 :=
  (pow_le_pow_left₀ A.X.1.le A.X_lt.le 2).trans_lt A.H.small
end Zone

end PL01.Family.Relative.Threshold
