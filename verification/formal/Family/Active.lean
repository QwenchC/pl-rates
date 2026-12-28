import Family.AllTimes
/-! A tight step fixes the terminal quadratic, the gradient ratio and an active contact. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma near_point {y : E} {A : E → ℝ} {K L : ℝ} (ha : Continuous A)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ o : E, ‖o-y‖^2 ≤ ε*K ∧ A o ≤ ε*L) :
    A y ≤ 0 := by
  choose! o ho hm using h
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto o (𝓝[>] 0) (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hl : Tendsto (fun ε : ℝ => √(ε*K)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hi.mul_const K).sqrt
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hl
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with t h
    rw [dist_eq_norm]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (ho t h.1 h.2)
  have hl : Tendsto (fun ε : ℝ => ε*L) (𝓝[>] 0) (𝓝 0) := by simpa using hi.mul_const L
  apply le_of_tendsto_of_tendsto (ha.continuousAt.tendsto.comp ht) hl
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with t h
  exact hm t h.1 h.2

structure Tight (κ : Param) (F : Smooth E) (x y : E) : Prop where
  pl : PL F κ.p
  lower : Strong F κ.lower
  nonneg : ∀ u, 0 ≤ F.f u
  pos : 0 < F.f x
  move : y = step F (1+κ.d) x
  hit : F.f y = κ.Q*F.f x

namespace Tight
variable (H : Tight κ F x y)
include H

lemma orthogonal : ⟪F.g x,F.g y⟫=0 := by
  have h (σ : ℝ) (hs : σ^2=1) : σ*⟪F.g y,F.g x⟫ ≤ 0 := by
    apply drop_error (k:=F.f x)
    intro ε he _
    obtain ⟨B,_,hB⟩ := exists_angle.{u} κ he hs
    have hy := hB F H.pl H.lower H.nonneg x
    dsimp only at hy
    rw [← H.move,H.hit] at hy
    linarith only [hy]
  rw [real_inner_comm]
  linarith only [h 1 (by norm_num), h (-1) (by norm_num)]

lemma pos_grad : 0 < ‖F.g x‖ := by
  have h := (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) κ.pl_pos) H.pos).trans_le (H.pl x)
  exact lt_of_not_ge (fun he => by rw [le_antisymm he (norm_nonneg _)] at h; norm_num at h)

lemma pos_y : 0 < F.f y := H.hit.symm ▸ mul_pos κ.Qpos H.pos

lemma speed_lt : ‖F.g x‖^2 < 2*F.f x := by
  have h1 : 0 < κ.Q-κ.d^2 := sub_pos.mpr ((sq_lt_sq₀ κ.dpos.le (rho_pos _ _).le).mpr
    (crit_gap_high κ (star_spec κ).1.le))
  have h := upper_quad F x y
  rw [show y-(x-F.g x)= -(κ.d • F.g x) by rw [H.move,step];module,norm_neg,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,H.hit] at h
  have h2 : κ.d^2 < 1 := by nlinarith [κ.dpos,κ.dlt]
  by_contra! hn
  linarith only [h,mul_pos h1 H.pos,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h2.le)]

lemma active :
    ‖F.g y‖^2 = κ.Q*‖F.g x‖^2 ∧ slack F κ (excess F x κ.Q) (y-F.g y) x=0 := by
  let W := excess F x κ.Q
  let A (o : E) := |‖y-o‖^2-κ.Q*‖F.g x‖^2| + κ.j*|slack F κ W o x|
  have ha : Continuous A := by unfold A slack; fun_prop
  obtain ⟨K,hK⟩ := κ.shares H.pl H.lower H.nonneg x y y
  have hh : A (y-F.g y) ≤ 0 := by
    apply near_point (K:=((2+κ.j)*K)/κ.n) (L:=(3+2*κ.j)*K) ha
    intro ε he he'
    obtain ⟨o,hx,hy,_,hs⟩ := hK ε he he'
    change -ε*K ≤ slack F κ W o x at hx
    change -ε*K ≤ slack F κ W o y at hy
    change ‖step F (1+κ.d) x-o‖^2+κ.j*slack F κ W o x ≤ κ.Q*‖F.g x‖^2+ε*K at hs
    rw [← H.move] at hs
    have ht := mul_le_mul_of_nonneg_left hx κ.jpos.le
    rw [slack,H.hit] at hy
    unfold W excess at hy
    have hn := mul_nonneg κ.npos.le (sq_nonneg ‖F.g y-(y-o)‖)
    refine ⟨o,?_,?_⟩
    · rw [show o-(y-F.g y)=F.g y-(y-o) by abel,← mul_div_assoc,le_div_iff₀ κ.npos]
      linarith only [hy,hs,ht]
    have h0 : 0 ≤ (2+κ.j)*(ε*K) := by linarith only [hy,hs,ht,hn]
    have h1 : 0 ≤ ε*K := nonneg_of_mul_nonneg_right h0 (by have := κ.jpos;positivity)
    have h2 := mul_nonneg κ.jpos.le h1
    unfold A
    rw [← abs_of_pos κ.jpos,← abs_mul]
    rw [abs_of_pos κ.jpos]
    rcases le_total 0 (‖y-o‖^2-κ.Q*‖F.g x‖^2) with H1|H1 <;>
      rcases le_total 0 (κ.j*slack F κ W o x) with H2|H2 <;>
      simp only [abs_of_nonneg,abs_of_nonpos,H1,H2] <;> linarith only [hy,hs,ht,hn,h1,h2]
  unfold A at hh
  rw [sub_sub_cancel] at hh
  have hp := κ.jpos
  have h1 := abs_nonneg (‖F.g y‖^2-κ.Q*‖F.g x‖^2)
  have h2 := mul_nonneg hp.le (abs_nonneg (slack F κ W (y-F.g y) x))
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hh,h2])),
    abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right (by linarith only [hh,h1]) hp)⟩

lemma at_link :
    let v := link κ κ.d (F.g x) (F.g y)
    2*F.f (y+v)=2*F.f y+2*⟪F.g y,v⟫+‖v‖^2 := by
  intro v
  have h := (zig κ).stability (star_spec κ).1 H.pl H.lower H.nonneg x (right_mem_Icc.mpr zero_le_one)
  change ‖F.g (step F (1+κ.d) x+1 • link κ κ.d (F.g x) (F.g (step F (1+κ.d) x)))-
    F.g (step F (1+κ.d) x)-1 • link κ κ.d (F.g x) (F.g (step F (1+κ.d) x))‖^2 ≤
    _*(κ.Q*F.f x-F.f (step F (1+κ.d) x)) at h
  rw [← H.move,one_smul,H.hit,sub_self,mul_zero] at h
  have he : F.g (y+v)-F.g y-v=0 := norm_eq_zero.mp (by nlinarith only [h])
  have ht := upper_quad F y (y+v)
  have hl := upper_quad F (y+v) y
  rw [show y+v-(y-F.g y) = F.g y+v by abel,norm_add_sq_real] at ht
  rw [show F.g (y+v)=F.g y+v by exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he),
    show y-(y+v-(F.g y+v))=F.g y by abel,norm_add_sq_real] at hl
  linarith only [ht,hl]

lemma initial :
    ∃ w > 0, 2*κ.a*F.f x=w^2+κ.a*‖F.g x‖^2 := by
  have h : 0 < 2*κ.a*F.f x-κ.a*‖F.g x‖^2 := by
    linarith only [mul_lt_mul_of_pos_left H.speed_lt κ.ha]
  exact ⟨_,Real.sqrt_pos.mpr h,by rw [Real.sq_sqrt h.le];ring⟩

lemma gap_zero (hval : 2*κ.a*F.f x=w^2+κ.a*‖F.g x‖^2)
    (hr : (w-κ.a*τ)^2=κ.Q*w^2) :
    gap κ (F.g x) w τ (-(κ.d • F.g x)-F.g y)=0 := by
  have hW : excess F x κ.Q=(w-κ.a*τ)^2/κ.a := by
    have ha := κ.ha
    rw [excess,hr]
    field_simp
    linear_combination κ.Q*hval
  rw [← start_slack _ _ hval,← hW,show center F x (-(κ.d • F.g x)-F.g y) = y-F.g y by
    rw [H.move,center,step];module]
  exact H.active.2
end Tight

#print axioms Tight.active
end PL01.Family
