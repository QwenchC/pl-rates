import Family.Forced
import Family.FirstOrder
import Family.Anchor
/-! Equality on the open critical branch retains the common endpoint support. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}
structure Peak (κ : Param) (z : ℝ) (F : Smooth E) (x y : E) : Prop where
  interior : 0 < z
  pl : PL F κ.p
  lower : Strong F κ.lower
  nonneg : ∀ u, 0 ≤ F.f u
  pos : 0 < F.f x
  move : y = step F (1+critical κ z) x
  hit : F.f y = (rho κ z)^2*F.f x

namespace Peak
variable {z : ℝ} (H : Peak κ z F x y)
include H

lemma pos_grad : 0 < ‖F.g x‖ := by
  have h := (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) κ.pl_pos) H.pos).trans_le (H.pl x)
  exact lt_of_not_ge (fun he => by rw [le_antisymm he (norm_nonneg _)] at h; norm_num at h)

lemma pos_y : 0 < F.f y := H.hit.symm ▸ mul_pos (pow_pos (rho_pos κ z) 2) H.pos

lemma speed_lt : ‖F.g x‖^2 < 2*F.f x := by
  have h1 : 0 < (rho κ z)^2-critical κ z^2 := sub_pos.mpr ((sq_lt_sq₀ (critical_pos κ H.interior.le).le (rho_pos _ _).le).mpr
    (crit_gap_high κ H.interior.le))
  have h := upper_quad F x y
  rw [show y-(x-F.g x)= -(critical κ z • F.g x) by rw [H.move,step];module,norm_neg,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,H.hit] at h
  have h2 : critical κ z^2 < 1 := by nlinarith [(critical_pos κ H.interior.le),(critical_lt_one κ H.interior.le)]
  by_contra! hn
  linarith only [h,mul_pos h1 H.pos,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h2.le)]

lemma active :
    ‖F.g y‖^2 = (rho κ z)^2*‖F.g x‖^2 ∧ slack F κ (excess F x (rho κ z ^ 2)) (y-F.g y) x=0 := by
  let W := excess F x (rho κ z ^ 2)
  let A (o : E) := |‖y-o‖^2-(rho κ z)^2*‖F.g x‖^2| + (z / root κ z)*|slack F κ W o x|
  have ha : Continuous A := by unfold A slack; fun_prop
  obtain ⟨K,hK⟩ := (canonical κ H.interior.le).sharing H.interior H.pl H.lower H.nonneg x y y
  have hh : A (y-F.g y) ≤ 0 := by
    apply near_point (K:=((2+(z / root κ z))*K)/κ.n) (L:=(3+2*(z / root κ z))*K) ha
    intro ε he he'
    obtain ⟨o,hx,hy,_,hs⟩ := hK ε he he'
    change -ε*K ≤ slack F κ W o x at hx
    change -ε*K ≤ slack F κ W o y at hy
    change ‖step F (1+critical κ z) x-o‖^2+(z / root κ z)*slack F κ W o x ≤ (rho κ z)^2*‖F.g x‖^2+ε*K at hs
    rw [← H.move] at hs
    have ht := mul_le_mul_of_nonneg_left hx (div_pos H.interior (root_pos κ H.interior.le)).le
    rw [slack,H.hit] at hy
    unfold W excess at hy
    have hn := mul_nonneg κ.npos.le (sq_nonneg ‖F.g y-(y-o)‖)
    refine ⟨o,?_,?_⟩
    · rw [show o-(y-F.g y)=F.g y-(y-o) by abel,← mul_div_assoc,le_div_iff₀ κ.npos]
      linarith only [hy,hs,ht]
    have h0 : 0 ≤ (2+(z / root κ z))*(ε*K) := by linarith only [hy,hs,ht,hn]
    have h1 : 0 ≤ ε*K := nonneg_of_mul_nonneg_right h0 (by have := (div_pos H.interior (root_pos κ H.interior.le));positivity)
    have h2 := mul_nonneg (div_pos H.interior (root_pos κ H.interior.le)).le h1
    unfold A
    rw [← abs_of_pos (div_pos H.interior (root_pos κ H.interior.le)),← abs_mul]
    rw [abs_of_pos (div_pos H.interior (root_pos κ H.interior.le))]
    rcases le_total 0 (‖y-o‖^2-(rho κ z)^2*‖F.g x‖^2) with H1|H1 <;>
      rcases le_total 0 ((z / root κ z)*slack F κ W o x) with H2|H2 <;>
      simp only [abs_of_nonneg,abs_of_nonpos,H1,H2] <;> linarith only [hy,hs,ht,hn,h1,h2]
  unfold A at hh
  rw [sub_sub_cancel] at hh
  have hp := (div_pos H.interior (root_pos κ H.interior.le))
  have h1 := abs_nonneg (‖F.g y‖^2-(rho κ z)^2*‖F.g x‖^2)
  have h2 := mul_nonneg hp.le (abs_nonneg (slack F κ W (y-F.g y) x))
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hh,h2])),
    abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right (by linarith only [hh,h1]) hp)⟩

lemma at_link :
    let v := link κ (critical κ z) (F.g x) (F.g y)
    2*F.f (y+v)=2*F.f y+2*⟪F.g y,v⟫+‖v‖^2 := by
  intro v
  have h := (canonical κ H.interior.le).stability H.interior H.pl H.lower H.nonneg x (right_mem_Icc.mpr zero_le_one)
  change ‖F.g (step F (1+critical κ z) x+1 • link κ (critical κ z) (F.g x) (F.g (step F (1+critical κ z) x)))-
    F.g (step F (1+critical κ z) x)-1 • link κ (critical κ z) (F.g x) (F.g (step F (1+critical κ z) x))‖^2 ≤
    _*((rho κ z)^2*F.f x-F.f (step F (1+critical κ z) x)) at h
  rw [← H.move,one_smul,H.hit,sub_self,mul_zero] at h
  have he : F.g (y+v)-F.g y-v=0 := norm_eq_zero.mp (by nlinarith only [h])
  have ht := upper_quad F y (y+v)
  have hl := upper_quad F (y+v) y
  rw [show y+v-(y-F.g y) = F.g y+v by abel,norm_add_sq_real] at ht
  rw [show F.g (y+v)=F.g y+v by exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he),
    show y-(y+v-(F.g y+v))=F.g y by abel,norm_add_sq_real] at hl
  linarith only [ht,hl]

end Peak

namespace Peak
variable {z : ℝ} (H : Peak κ z F x y)
include H

lemma stationary :
    2*rho κ z*rho' κ z*F.f x+critical' κ z*⟪F.g y,F.g x⟫=0 := by
  let δ := fun q => critical κ q-critical κ z
  let A := fun q => rho κ q^2*F.f x+δ q*⟪F.g y,F.g x⟫+δ q^2*F.f x
  have hzero : δ z=0 := sub_self _
  have hm : IsLocalMin A z := by
    filter_upwards [lt_mem_nhds H.interior] with q hq
    have hu := (canonical κ hq.le).step_bound H.pl H.lower (H.nonneg x)
    have hv := (abs_le.mp (F.quadratic y (-(δ q • F.g x)))).1
    rw [show y+ -(δ q • F.g x)=x-(1+critical κ q) • F.g x by rw [H.move];unfold step δ;module,
      inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hv
    change A z ≤ A q
    unfold A
    rw [hzero]
    linarith only [hv,hu,H.hit,mul_le_mul_of_nonneg_left (F.descent H.nonneg x) (sq_nonneg (δ q))]
  have hd : HasDerivAt δ (critical' κ z) z := (critical_der κ H.interior).sub_const _
  have hh := hm.hasDerivAt_eq_zero (((((rho_der κ H.interior).pow 2).mul_const (F.f x)).add
    (hd.mul_const ⟪F.g y,F.g x⟫)).add ((hd.pow 2).mul_const (F.f x)))
  simp only [hzero,show 2-1=1 by rfl,pow_one,mul_zero,zero_mul,add_zero,Nat.cast_ofNat] at hh
  exact hh

lemma constraint :
    (cpoly κ (critical κ z)-κ.n*rho κ z^2)*‖F.g x‖^2+
      2*k κ (critical κ z)*⟪F.g y,F.g x⟫ = (1-rho κ z^2)*(2*F.f x) := by
  have h := H.active.2
  rw [slack_start,← H.move,sub_sub_cancel,H.active.1,real_inner_comm] at h
  rw [Param.n]
  linarith only [h]

end Peak

#print axioms Peak.active
#print axioms Peak.stationary
end PL01.Family
