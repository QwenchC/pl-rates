import Family.ShortHit
/-! Equalities at positive steps up to one from the same auxiliary path. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}

variable [CompleteSpace E] {F : Smooth E} {x y : E} {h : ℝ}

lemma speed_init (pl : PL F κ.p) (he : ‖F.g x‖^2 < 2*F.f x) :
    ∃ w > 0, w ≤ ‖F.g x‖ ∧ 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2 := by
  have ha := κ.ha
  let w := Real.sqrt (2*κ.a*F.f x-κ.a*‖F.g x‖^2)
  have hp : 0 < 2*κ.a*F.f x-κ.a*‖F.g x‖^2 := by linarith only [mul_lt_mul_of_pos_left he ha]
  have hw : 0 < w := Real.sqrt_pos.mpr hp
  have hv : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2 := by
    unfold w
    rw [Real.sq_sqrt hp.le]
    ring
  refine ⟨w,hw,?_,hv⟩
  apply (sq_le_sq₀ hw.le (norm_nonneg _)).mp
  have hh := pl x
  rw [Param.p] at hh
  field_simp at hh
  linarith only [hv,hh]

lemma size_limit {F : Smooth E} {x y : E} {r : ℝ}
    (h : ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      ∃ v : E, ‖v-F.g y‖^2/2 ≤ ‖v‖^2-(r*‖F.g x‖)^2+ε*K ∧ ‖v‖^2 ≤ (r*‖F.g x‖)^2) :
    ‖F.g y‖^2=r^2*‖F.g x‖^2 := by
  obtain ⟨K,hK⟩ := h
  let A (v : E) := |‖v‖^2-(r*‖F.g x‖)^2|
  have hA : A (F.g y) ≤ 0 := by
    apply near_point (K:=2*K) (L:=K) (by unfold A;fun_prop)
    intro ε he he'
    obtain ⟨v,h1,h2⟩ := hK ε he he'
    refine ⟨v,by linarith only [h1,h2],?_⟩
    unfold A
    rw [abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith only [h1,sq_nonneg ‖v-F.g y‖]
  unfold A at hA
  rw [abs_nonpos_iff,sub_eq_zero,mul_pow] at hA
  exact hA

lemma small_hit (pl : PL F κ.p) (hf : Strong F κ.lower) (hx : 0 < F.f x)
    (hh : 0 < h) (hh' : h ≤ 1) (hy : y=step F h x) (hit : F.f y=(1-κ.p*h)^2*F.f x) :
    ‖F.g x‖^2=2*κ.p*F.f x ∧ ‖F.g y‖^2=2*κ.p*F.f y := by
  let r := 1-κ.p*h
  have hr : 1-h < r := by unfold r;linarith only [mul_lt_mul_of_pos_right κ.pl_lt hh]
  have hd := sub_nonneg.mpr hh'
  have ha := κ.ha
  have hy' : y-(x-F.g x)=(1-h) • F.g x := by rw [hy,step];module
  have hspeed : ‖F.g x‖^2 < 2*F.f x := by
    have hb := upper_quad F x y
    rw [hy',norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,mul_pow,hit] at hb
    have h1 := (sq_lt_sq₀ hd (hd.trans hr.le)).mpr hr
    have h2 : (1-h)^2 < 1 := by nlinarith only [hh,hh']
    by_contra! hn
    unfold r at h1
    linarith only [hb,mul_lt_mul_of_pos_right h1 hx,
      mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h2.le)]
  obtain ⟨w,hw,hm,hv⟩ := speed_init pl hspeed
  let S := h*w/(1+κ.a)
  have hS : 0 < S := by unfold S; positivity
  have hrw : w-κ.a*S=r*w := by unfold S r Param.p;field_simp
  have hs : κ.a*S < w := sub_pos.mp (hrw.symm ▸ mul_pos (hd.trans_lt hr) hw)
  have eq : (w-κ.a*S)^2/κ.a + (r*‖F.g x‖)^2 = 2*F.f y := by
    rw [hrw,hit]
    change _ = 2*(r^2*F.f x)
    field_simp
    linear_combination -(r^2)*hv
  let K := |errorAt F x y S|
  let U := (1-h)*‖F.g x‖+S
  have hU : 0 ≤ U := add_nonneg (mul_nonneg hd (norm_nonneg _)) hS.le
  have eqU : r*‖F.g x‖-U=h*(‖F.g x‖-w)/(1+κ.a) := by
    unfold U S r Param.p
    field_simp
    ring
  have hU' : U ≤ r*‖F.g x‖ := sub_nonneg.mp (eqU.symm ▸
    div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hm)) (by positivity))
  have ht (ε : ℝ) (he : 0 < ε) (he' : ε < 1/2) :
      ∃ v : E, ‖v-F.g y‖^2/2 ≤ ‖v‖^2-(r*‖F.g x‖)^2+ε*K ∧ ‖v‖ ≤ U := by
    obtain ⟨η,hη,hη',⟨Y⟩⟩ := full_path hf hS hs hv pl he he'
    let v := y-center F x (Y.Y S)
    have h := Y.at_point hS hη hη' he' y
    rw [errorVec,delta,norm_sub_rev] at h
    refine ⟨v,?_,?_⟩
    · unfold v K
      linarith only [h,eq]
    · rw [show v = y-(x-F.g x)-Y.Y S by unfold v center;abel,hy']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
      exact add_le_add le_rfl (Y.bound (right_mem_Icc.mpr hS.le))
  have hU'' : r*‖F.g x‖ ≤ U := by
    apply (sq_le_sq₀ (hU.trans hU') hU).mp
    apply drop_error (k:=K)
    intro ε he he'
    obtain ⟨v,h1,h2⟩ := ht ε he he'
    linarith only [h1,sq_nonneg ‖v-F.g y‖,pow_le_pow_left₀ (norm_nonneg _) h2 2]
  have hh0 : h*(‖F.g x‖-w)=0 :=
    (div_eq_zero_iff.mp (eqU.symm.trans (sub_eq_zero.mpr (le_antisymm hU'' hU')))).resolve_right (by positivity)
  rw [← sub_eq_zero.mp ((mul_eq_zero.mp hh0).resolve_left hh.ne')] at hv
  have h0 : ‖F.g x‖^2=2*κ.p*F.f x := by
    rw [Param.p]
    field_simp
    linarith only [hv]
  have h1 : ‖F.g y‖^2=r^2*‖F.g x‖^2 := by
    apply size_limit
    refine ⟨K,?_⟩
    intro ε he he'
    obtain ⟨v,h1,h2⟩ := ht ε he he'
    exact ⟨v,h1,pow_le_pow_left₀ (norm_nonneg _) (h2.trans hU') 2⟩
  refine ⟨h0,?_⟩
  rw [h1,h0,hit]
  unfold r
  ring

#print axioms small_hit
end PL01.Family
