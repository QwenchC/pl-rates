import Family.Control
/-! Two auxiliary steps control the inner product of successive gradients. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E}


namespace Param
variable (κ : Param)
def d := critical κ (starZ κ)
def Q := rho κ (starZ κ)^2
def j := starZ κ / root κ (starZ κ)

lemma dpos : 0 < κ.d := critical_pos κ (star_spec κ).1.le
lemma dlt : κ.d < 1 := critical_lt_one κ (star_spec κ).1.le
lemma kpos : 0 < k κ κ.d := by rw [k,d,critical_eq];exact critK_pos _ _
lemma Qpos : 0 < κ.Q := pow_pos (rho_pos _ _) _
lemma Qlt : κ.Q < 1 := by
  rw [Q]
  exact pow_lt_one₀ (rho_pos _ _).le (rho_lt _ (star_spec κ).1.le) (by norm_num)
lemma jpos : 0 < κ.j := div_pos (star_spec κ).1 (root_pos _ (star_spec κ).1.le)
lemma star_bound (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    F.f (step F (1+κ.d) x) ≤ κ.Q*F.f x := (zig κ).step_bound pl hf (hn x)
lemma stationary : HasDerivAt (fun z => rho κ z^2) 0 (starZ κ) := by
  have hh := (rho_der κ (star_spec κ).1).pow 2
  have he : rho' κ (starZ κ)=0 := by rw [rho',← direction,(star_spec κ).2,mul_zero,zero_mul]
  simpa only [he,mul_zero,Pi.pow_apply] using! hh

lemma probe {a σ : ℝ} (ha : 0 < a) (hs : σ ≠ 0) :
    ∃ z, 0 < z ∧ σ*(critical κ z-κ.d)<0 ∧
      rho κ z^2-κ.Q+(critical κ z-κ.d)^2 ≤ -a*σ*(critical κ z-κ.d) := by
  let f := fun z => rho κ z^2-κ.Q+(critical κ z-κ.d)^2+a*σ*(critical κ z-κ.d)
  have ht := (critical_der κ (star_spec κ).1).sub_const κ.d
  have he : critical κ (starZ κ)-κ.d=0 := sub_self _
  have hd : HasDerivAt f (a*σ*critical' κ (starZ κ)) (starZ κ) := by
    have hh := (((κ.stationary.sub_const κ.Q).add (ht.pow 2)).add (ht.const_mul (a*σ)))
    simpa only [he,show 2-1=1 by rfl,pow_one,mul_zero,zero_mul,zero_add,Pi.pow_apply] using! hh
  have hm : ¬ IsLocalMin f (starZ κ) := fun h =>
    (mul_ne_zero (mul_ne_zero ha.ne' hs) (critical'_pos κ (star_spec κ).1.le).ne') (h.hasDerivAt_eq_zero hd)
  have hz : ∃ z : ℝ, 0 < z ∧ f z < f (starZ κ) := by
    by_contra! h
    apply hm
    filter_upwards [lt_mem_nhds (star_spec κ).1] with z hz
    exact h z hz
  obtain ⟨z,hz,hh⟩ := hz
  have hne : z ≠ starZ κ := by rintro rfl;exact lt_irrefl _ hh
  have h0 : f (starZ κ)=0 := by simp only [f,he,Q];ring
  rw [h0] at hh
  unfold f at hh
  have hρ : κ.Q < rho κ z^2 := (sq_lt_sq₀ (rho_pos _ _).le (rho_pos _ _).le).mpr
    (rho_min κ hz.le hne)
  refine ⟨z,hz,?_,by linarith only [hh]⟩
  apply neg_of_mul_neg_right _ ha.le
  linarith only [hh,hρ,sq_nonneg (critical κ z-κ.d)]
end Param

def angleBound.{v} (κ : Param) (a σ B : ℝ) :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E), PL F κ.p → Strong F κ.lower → (∀ u, 0 ≤ F.f u) → ∀ x,
    let y := step F (1+κ.d) x
    σ*⟪F.g y,F.g x⟫ ≤ a*F.f x+B*(κ.Q*F.f x-F.f y)

lemma angle_scalar {a σ B d u f y C Q : ℝ}
    (hs : σ^2=1) (hf : 0 ≤ f) (hc : C-Q+d^2 ≤ -a*σ*d)
    (hd : σ*d<0) (hB : B=1/(-σ*d)) (hy : y-d*u-d^2*f ≤ C*f) :
    σ*u ≤ a*f+B*(Q*f-y) := by
  have hp : 0 < -σ*d := by linarith only [hd]
  have he : B*(-σ*d)=1 := hB.symm ▸ one_div_mul_cancel hp.ne'
  apply le_of_mul_le_mul_left _ hp
  linarith only [hy,mul_le_mul_of_nonneg_right hc hf,
    congrArg (fun x => x*(Q*f-y)) he,congrArg (fun x => x*(d*u)) hs]

theorem exists_angle.{v} (κ : Param) {a σ : ℝ} (ha : 0 < a) (hs : σ^2=1) :
    ∃ B > 0, angleBound.{v} κ a σ B := by
  have hs' : σ ≠ 0 := by intro h;rw [h] at hs;norm_num at hs
  obtain ⟨z,hz,hd,hh⟩ := κ.probe ha hs'
  let δ := critical κ z-κ.d
  refine ⟨1/(-σ*δ),one_div_pos.mpr (by unfold δ;linarith only [hd]),?_⟩
  intro E _ _ _ F pl hl hn x y
  refine angle_scalar hs (hn x) hh hd rfl ?_
  have h := (canonical κ hz.le).step_bound pl hl (hn x)
  have hv := (abs_le.mp (F.quadratic y (-(δ • F.g x)))).1
  rw [show y+ -(δ • F.g x)=x-(1+critical κ z) • F.g x by unfold y step δ;module,
    inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hv
  change _ - δ*_ - δ^2*_ ≤ _
  linarith only [hv,h,mul_le_mul_of_nonneg_left (F.descent hn x) (sq_nonneg δ)]

#print axioms exists_angle
end PL01.Family
