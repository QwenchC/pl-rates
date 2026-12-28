import Family.Jacobi
/-! Lift only the descent walk to provide a transverse direction.
This operation leaves any positive lower curvature constraint intact. -/
open Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def embed : E →L[ℝ] WithLp 2 (E × ℝ) :=
  (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [CompleteSpace E] in
lemma embed_norm (x : E) : ‖embed x‖ = ‖x‖ := PL01.up_norm _

def Walk.up {w S ε : ℝ} {g : E} (Y : Walk g κ w S ε) :
    Walk (embed g) κ w S ε where
  Y t := embed (Y.Y t)
  V t := embed (Y.V t)
  init := by rw [Y.init,map_zero]
  der t ht := embed.hasFDerivAt.comp_hasDerivWithinAt t (Y.der t ht)
  speed t ht := by rw [embed_norm];exact Y.speed t ht
  obs t ht := by
    rw [embed_norm]
    have eq : ⟪embed g,embed (Y.Y t)⟫ = ⟪g,Y.Y t⟫ := by
      change ⟪toLp 2 (g,(0:ℝ)),toLp 2 (Y.Y t,(0:ℝ))⟫ = _
      simp [prod_inner_apply]
    rw [eq];exact Y.obs t ht

theorem lifted_bound {F : Smooth E} {w τ c b₀ d S U r : ℝ}
    {x : E} {g : WithLp 2 (E × ℝ)} (C : Barrier g κ w τ c b₀) (D : C.EndData d)
    (hg : g = embed (F.g x)) (hd : 0 ≤ d) (hS : τ ≤ S) (hs : κ.a*S < w)
    (hU : 0 < U) (hh : ‖C.Z τ+d • g‖^2 ≤ U^2)
    (hr : w-κ.a*S = r*w) (hfin : U+(S-τ) ≤ r*‖g‖)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F (κ.a/(1+κ.a))) (hf : Strong F κ.lower) :
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x := by
  subst g
  rw [embed_norm] at hfin
  have ha := C.pos
  apply drop_error (k := (((1+(S-τ)/U)*D.err)+errBudget S d ‖F.g x‖)/2)
  intro ε he he'
  obtain ⟨Y,h⟩ := path_witness hf hd (C.time.trans_le hS) hs hval pl he he'
  have h1 := C.extend D (Y:=Y.up) hS he hU hh
  change ‖embed (Y.Y S)+d • embed (F.g x)‖^2 ≤ _ at h1
  rw [← map_smul,← map_add,embed_norm] at h1
  have hb := pow_le_pow_left₀ (add_nonneg hU.le (sub_nonneg.mpr hS)) hfin 2
  have hk : (w-κ.a*S)^2/κ.a + (r*‖F.g x‖)^2 = 2*(r^2*F.f x) := by
    rw [hr]
    field_simp
    linear_combination -(r^2) * hval
  linarith only [hb,hk,h1,h]

namespace Pattern
variable {d r w c : ℝ} (C : Pattern κ d r) (D : Axes E)

omit [CompleteSpace E] in
lemma terminal_norm (hw : 0 < w) (hc : 0 < c) :
    ‖(C.barrier D hw hc).Z (C.time w)+d • c • C.g D w‖^2 =
      c^2*((C.P*w)^2+(C.z*r*w)^2) := by
  change ‖c • C.Z D w (C.time w)+d • c • C.g D w‖^2 = _
  rw [smul_comm d c,← smul_add,C.Z_end D hw,norm_smul,Real.norm_eq_abs,abs_of_pos hc,
    mul_pow,T,N,axes_sq (D.Tnorm _) (D.Nnorm _) (D.TN _)]

omit [CompleteSpace E] in
lemma finish (hw : 0 < w) (hc : 0 < c) (hm : w ≤ ‖c • C.g D w‖) :
    ∃ U : ℝ, 0 < U ∧ ‖(C.barrier D hw hc).Z (C.time w)+d • c • C.g D w‖^2 ≤ U^2 ∧
      U + (C.length w-C.time w) ≤ r*‖c • C.g D w‖ := by
  have hr := C.rpos
  have hp := C.tangent
  rw [C.terminal_norm D hw hc,norm_smul,Real.norm_eq_abs,abs_of_pos hc,C.gnorm D hw,
      length,add_sub_cancel_left]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,C.gnorm D hw] at hm
  rcases mul_eq_zero.mp C.flat with h|h
  · rw [h,Mzero,one_mul] at hm ⊢
    refine ⟨c*C.P*w,by positivity,le_of_eq (by ring),?_⟩
    have he := congrArg (fun x => x*(c*w)) C.end₁
    linarith only [he,mul_le_mul_of_nonneg_left hm C.extra]
  · have hmz := Mpos C.z
    refine ⟨r*(c*(M C.z*w)),by positivity,le_of_eq ?_,by simp [h]⟩
    have hp' : C.P = r := by linarith only [C.end₁,h]
    simp only [hp',mul_pow,Msq]
    ring
include C in
theorem positive {F : Smooth E} (pl : PL F (κ.a/(1+κ.a))) (hf : Strong F κ.lower) (x : E) :
    PositiveBound κ.a d r F x := by
  intro w hw hm hv
  have hg := hw.trans_le hm
  let D := up_axes (F.g x) hg
  let c := ‖F.g x‖/(M C.z*w)
  have hc : 0 < c := div_pos hg (mul_pos (Mpos _) hw)
  have hj : c • C.g D w = embed (F.g x) := by
    change c • (M C.z*w) • ‖F.g x‖⁻¹ • toLp 2 (F.g x,(0:ℝ)) = toLp 2 (F.g x,(0:ℝ))
    rw [smul_smul,show c*(M C.z*w) = ‖F.g x‖ from
      div_mul_cancel₀ _ (mul_pos (Mpos _) hw).ne',smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
  have hm' : w ≤ ‖c • C.g D w‖ := by rw [hj,embed_norm];exact hm
  obtain ⟨U,hU,h1,h2⟩ := C.finish D hw hc hm'
  exact lifted_bound (C.barrier D hw hc) (C.terminal D hw hc) hj C.step
    (C.time_le hw) (C.length_stop hw) hU h1 (C.final_r w) h2 hv pl hf

include C

/-- Apply the positive-excess estimate to smooth quadratics of curvature s. -/
lemma quad_bound {s : ℝ} (hs : κ.a/(1+κ.a) ≤ s) (hs' : s < 1) :
    (1-(1+d)*s)^2 ≤ r^2 := by
  have ha := C.pos
  have hs0 := (show 0 < κ.a/(1+κ.a) by positivity).trans_le hs
  let F := quad ℝ hs0.le hs'.le
  have hp : PL F (κ.a/(1+κ.a)) := quad_pl _ _ hs
  have h1 : 2*κ.a*F.f 1 = κ.a*s := by
    change 2*κ.a*(s/2*‖(1:ℝ)‖^2) = _
    rw [norm_one]
    ring
  have h2 : ‖F.g 1‖ = s := by
    change ‖s • (1:ℝ)‖ = _
    rw [smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_pos hs0]
  let w := √(κ.a*s*(1-s))
  have hw : 0 < w := Real.sqrt_pos.mpr (mul_pos (mul_pos ha hs0) (sub_pos.mpr hs'))
  have hv : 2*κ.a*F.f 1 = w^2 + κ.a*‖F.g 1‖^2 := by
    rw [h1,h2,show w ^ 2 = _ from Real.sq_sqrt (Real.sqrt_pos.mp hw).le]
    ring
  have hm : w ≤ ‖F.g 1‖ := by
    apply (sq_le_sq₀ hw.le (norm_nonneg _)).mp
    have hh := hp 1
    field_simp at hh
    linarith only [hh,hv]
  have hx := C.positive hp (strong_quad hs0.le hs'.le (κ.lower_le.le.trans hs)) 1 w hw hm hv
  have he : F.f (1-(1+d) • F.g 1) = (1-(1+d)*s)^2*F.f 1 := quad_step _ _ _ _
  rw [he] at hx
  have hf : 0 < F.f 1 := by
    change 0 < s/2 * ‖(1:ℝ)‖^2
    rw [norm_one]
    positivity
  exact le_of_mul_le_mul_right hx hf

lemma d_bound : d^2 ≤ r^2 := by
  have ha := C.pos
  have hp : κ.a/(1+κ.a) < 1 := by rw [div_lt_iff₀ (by positivity)];linarith
  have h : ContinuousAt (fun s => (1-(1+d)*s)^2) (1:ℝ) := by fun_prop
  have eq : (1-(1+d)*(1:ℝ))^2=d^2 := by ring
  rw [← eq]
  apply le_of_tendsto (h.continuousWithinAt (s:=Iio 1))
  filter_upwards [Ioo_mem_nhdsLT hp] with s hs
  exact C.quad_bound hs.1.le hs.2

theorem step_bound {F : Smooth E} (pl : PL F (κ.a/(1+κ.a))) (hl : Strong F κ.lower) {x : E} (hf : 0 ≤ F.f x) :
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x :=
  of_positive C.pos ⟨C.step,C.step'⟩ C.d_bound pl hf (C.positive pl hl x)

#print axioms step_bound
end Pattern
end PL01.Family
