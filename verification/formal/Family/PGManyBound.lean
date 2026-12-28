import Family.PGManyGram
/-! Smooth-sector interpolation and the reduction to a single inequality on the endpoint descent curve. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


namespace Sector

def dual (B : Sector E) (x : E) := ⟪B.g x,x⟫-‖B.g x‖^2/2-B.f x

variable (B : Sector E)

omit [CompleteSpace E] in
lemma dual_nonneg (x : E) : 0 ≤ B.dual x := by
  have h := B.interp 0 x
  simp only [B.val,B.grad,zero_sub,norm_neg,inner_neg_right] at h
  unfold dual
  linarith only [h]

omit [CompleteSpace E] in
lemma dual_zero : B.dual 0=0 := by simp [dual,B.grad,B.val]

omit [CompleteSpace E] in
lemma dual_le (x y : E) :
    ⟪B.g y-B.g x,x-B.g x⟫+B.dual x-B.dual y ≤ 0 := by
  have h := B.interp x y
  unfold dual
  simp only [inner_sub_left,inner_sub_right,norm_sub_sq_real,real_inner_self_eq_norm_sq,
    real_inner_comm (B.g x) (B.g y)] at h ⊢
  linarith only [h]

omit [CompleteSpace E] in
lemma dual_cap (x : E) : B.dual x-⟪B.g x,x-B.g x⟫ ≤ 0 := by
  simpa [B.dual_zero,B.grad,inner_neg_left] using B.dual_le x 0

omit [CompleteSpace E] in
lemma dual_mixed (x y : E) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    2*s*⟪B.g x,y⟫-s^2*‖B.g x‖^2-2*s*B.dual x ≤ 2*B.f y := by
  have hu := B.interp y x
  have hl := B.interp y 0
  simp only [B.val,B.grad,inner_zero_left,sub_zero] at hl
  have he := sq_nonneg ‖B.g y-s • B.g x‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0] at he
  rw [norm_sub_sq_real,inner_sub_right] at hu
  unfold dual
  linarith only [he,mul_le_mul_of_nonneg_left hu h0,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1)]

end Sector

namespace Many.Chart
variable (B : Chart)

def allowance (C S : ℝ) := B.c*((B.m-B.i)*C^2+(B.N-B.i)*S^2)

lemma normal {C S H : ℝ} (hs : C^2+S^2=1)
    (he : H=(1-B.z^2)*C^2-2*B.ω*S^2) :
    (B.J*C)^2+(B.τ*S)^2=B.T+B.τ*H-B.allowance C S := by
  have hm : -2*B.z*B.m-B.m^2=B.z^2-1 := by unfold m;ring
  have hx := B.xx
  rw [hm] at hx
  unfold allowance
  linarith only [congrArg (fun t => t*C^2) hx,congrArg (fun t => t*S^2) B.yy,
    congrArg (fun t => B.τ*t) he,congrArg (fun t => B.T*t) hs]

set_option maxHeartbeats 600000 in
omit [CompleteSpace E] in
theorem reduce (F : Sector E) (x w g b q : E) {H : ℝ}
    (hstep : x=B.k • (g+F.g x)) (hw : F.g w=B.m • b) (hg : g=q-b)
    (hpl : 1 ≤ ‖g‖^2) (hzero : H+2*⟪g,w⟫+2*F.f w ≤ 0) :
    B.T+B.τ*H-B.from_path b q (F.dual w) ≤ ‖x-w‖^2 := by
  let v := F.g x-B.D • b
  let r := w-(B.m • b+B.ω • q)
  have eq1 : B.J • b+v=F.g x-F.g w := by
    rw [hw]
    unfold v
    rw [← B.je]
    module
  have eq2 : B.k • q+(B.k-1) • v=x-F.g x := by
    conv_rhs => lhs;rw [hstep,hg]
    have he : B.k*B.D=B.k+B.D := by linarith only [B.Dk]
    unfold v
    rw [sub_smul B.k,smul_sub,smul_smul,he,add_smul]
    module
  have eq3 : B.ω • q+r=w-F.g w := by rw [hw];unfold r;module
  have eq4 : B.J • b+B.τ • q+B.k • v-r=x-w := by
    rw [show B.J • b+B.τ • q+B.k • v-r =
      (B.J • b+v)+(B.k • q+(B.k-1) • v)-(B.ω • q+r) by unfold τ;module,
      eq1,eq2,eq3]
    module
  have eq5 : q-B.z • b=g+F.g w := by rw [hg,hw];unfold m;module
  have eq6 : B.m • b+B.ω • q+r=w := by unfold r;module
  have hn := B.nonneg b q v r (F.dual_nonneg x) (F.dual_nonneg w)
  unfold core at hn
  rw [eq4,eq5,eq6,eq1,eq2,eq3,← hw,← hg] at hn
  have h4 : F.dual x-F.dual w-⟪F.g x-F.g w,x-F.g x⟫ ≤ 0 := by
    have h := F.dual_le x w
    rw [← neg_sub (F.g x),inner_neg_left] at h
    linarith only [h]
  have h5 : 2*⟪g+F.g w,w⟫-‖F.g w‖^2-2*F.dual w ≤ -H := by
    rw [inner_add_left]
    unfold Sector.dual
    linarith only [hzero]
  linarith only [hn,mul_le_mul_of_nonneg_left hpl B.Tp.le,
    mul_le_mul_of_nonneg_left h5 B.tp.le,
    mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans B.np.le) (F.dual_le w x),
    mul_nonpos_of_nonneg_of_nonpos B.rp.le (F.dual_cap w),
    mul_nonpos_of_nonneg_of_nonpos B.Dp.le h4]

/- This final algebraic implication takes the scalar descent-path estimate
    as an explicit hypothesis. The latter comes from integration on the arc. -/
omit [CompleteSpace E] in
theorem distance (F : Sector E) (x w g b q : E) {H C S loss : ℝ}
    (hs : C^2+S^2=1) (he : H=(1-B.z^2)*C^2-2*B.ω*S^2)
    (hstep : x=B.k • (g+F.g x)) (hw : F.g w=B.m • b) (hg : g=q-b)
    (hpl : 1 ≤ ‖g‖^2) (hzero : H+2*⟪g,w⟫+2*F.f w ≤ 0)
    (hpath : B.from_path b q (F.dual w)+loss ≤ B.allowance C S) :
    (B.J*C)^2+(B.τ*S)^2+loss ≤ ‖x-w‖^2 := by
  linarith only [B.reduce F x w g b q hstep hw hg hpl hzero,B.normal hs he,hpath]

end Many.Chart
namespace Many

theorem two_steps {R s t M chi : ℝ}
    (hR : 0 < R) (hs : R ≤ s) (ht : R ≤ t) (hm : 0 < M)
    (gap : chi/4 ≤ (s-R)/M+1-R/t) :
    R^2+(chi*R/4)*min M R ≤ s*t := by
  have ht' := hR.trans_le ht
  have a := mul_le_mul_of_nonneg_right gap
    (mul_pos hR (lt_min hm hR)).le
  have h1 : (s-R)/M*(R*min M R) ≤ (s-R)*R := by
    rw [mul_comm R,← mul_assoc,div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_right _ hR.le
    rw [div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hs)
  have h2 : (1-R/t)*(R*min M R) ≤ (t-R)*R := by
    rw [show 1-R/t=(t-R)/t by rw [sub_div,div_self ht'.ne'],mul_comm R,← mul_assoc,div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_right _ hR.le
    rw [div_le_iff₀ ht']
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ht) (sub_nonneg.mpr ht)
  linarith only [a,h1,h2,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]

end Many
#print axioms Sector.dual_mixed
#print axioms Many.Chart.distance
#print axioms Many.two_steps
end PL01.Family.PG
