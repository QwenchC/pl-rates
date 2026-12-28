import Papers.Window
/-! Instantiate the inner model and check the two axes exactly. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap

open Remote
variable {F₀ F₁ : Smooth Plane} {x₀ x₁ Y : Plane}

lemma window (D : Matched F₀ F₁ x₀ x₁ p ℓ H Q c σ R Y θ) (hl : ℓ ∈ Ico (-1:ℝ) 0) :
    Nonempty (Window p ℓ H Q θ) := by
  obtain ⟨ε,K,d,P⟩ := limits D.cpos D.spos hl.2 D.rpos
  obtain ⟨G⟩ := Gate.small Four P.kpos
  obtain ⟨A,a,p',ha,hp,hp',hA,hf⟩ := D.outer P hl.2
  let r := ‖Y‖
  have hr : 0 < r := norm_pos_iff.mpr D.pad.nonzero
  let e := (-r⁻¹) • Y
  have hE : Y=(-r) • e := by simp [e,smul_smul,hr.ne']
  have hn : ‖e‖=1 := by
    unfold e r
    simp [norm_smul,D.pad.nonzero]
  have step_e (t : ℝ) : x₁+t • e=probe Y (t/r) x₁ := by
    rw [probe,div_eq_mul_inv,sub_eq_add_neg]
    unfold e
    rw [smul_smul,mul_neg,neg_smul]
  have hc : ε ∈ Ioc (0:ℝ) 1 := ⟨P.amount.1,P.cap⟩
  let f := fun T : Tilt Four Plane => mixVal F₀ F₁ x₁ ε (T.mix 1) G
  let g := fun T : Tilt Four Plane => mixVec F₀ F₁ x₁ ε (T.mix 1) G
  refine ⟨D.pad.hp,hl,D.pad.hH,D.pad.hQ,e,hn,r,hr,F₀.f x₁,D.pad.hx,‖x₁-x₀‖+R+|G.radius|,
    A,a,ha,p',hp,hp',hA,?_,?_,f,g,fun T => D.mixed_local (T.mix_co 1) P G hl.1,
    ?_,?_,fun _ _ h h' => D.incoming P G h h',?_⟩
  · rw [hf,add_zero];exact D.start_strict hc
  · intro t
    rw [hf,step_e]
    exact D.step_strict hc _
  · intro T v h
    rw [hf]
    exact D.outside (T.mix_co 1) G ε v h
  · intro T he
    simp only [f,g,mixVal,mixVec,map_zero,G.base,G.slope_zero P.kpos,mul_zero,
      smul_zero,add_zero,avg,field,sub_zero,one_smul,one_mul,zero_mul,zero_smul]
    refine ⟨trivial,?_⟩
    have hv : (-r) • T.u=adjoint (T.mix 1) Y := by rw [hE,← he,map_smul,T.adjoint_one]
    have heq (v : Plane) : ‖adjoint (T.mix 1) v‖=‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (T.adjoint_norm 1 v)
    rw [hv,← map_sub,heq,heq]
    exact D.pad.error
  intro T he
  have hv (t : ℝ) : f T (t • T.u)=F₀.f (probe Y (t/r) x₁) := by
    simp [f,mixVal,(mix_axis T t).1,(mix_axis T t).2,G.base,he,step_e,avg]
  refine ⟨by rw [hv,mul_div_cancel_right₀ _ hr.ne'];exact D.pad.eqn,fun t ht => ?_⟩
  rw [hv]
  exact D.pad.strict _ (fun h => ht ((div_eq_iff hr.ne').mp h))

theorem window_exists (k : Param) (hm : 0 < k.m) (hl : k.lower ∈ Ico (-1:ℝ) 0) :
    Nonempty (Window k.p k.lower (starStep k) (Remote.optimumAt k) 0) := by
  obtain ⟨_,_,_,_,_,_,_,_,D⟩ := planar k hm
  exact window D hl

end PL01.Family.Ties
