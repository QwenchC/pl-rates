import PL01.Jacobi
/-! The complete Hilbert-space upper bound conditional only on a scalar Pattern. -/
open Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma step_of_barrier_eq {F : Smooth E} {a w τ c b₀ d S U r : ℝ} {g x : E}
    (C : Barrier g a w τ c b₀) (D : C.EndData d) (hg : g = F.g x)
    (hd : 0 ≤ d) (hS : τ ≤ S) (hs : a*S < w)
    (hU : 0 < U) (hh : ‖C.Z τ+d • g‖^2 ≤ U^2)
    (hr : w-a*S = r*w) (hfin : U+(S-τ) ≤ r*‖g‖)
    (hval : 2*a*F.f x = w^2+a*‖F.g x‖^2)
    (pl : PL F (a/(1+a))) :
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x := by
  subst g
  exact step_of_barrier C D hd hS hs hU hh hr hfin hval pl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma up_norm (x : E) : ‖(toLp 2 (x,(0:ℝ)))‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [prod_norm_sq_eq_of_L2]
  change ‖x‖^2 + ‖(0:ℝ)‖^2 = ‖x‖^2
  simp

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma fst_le (x : WithLp 2 (E × ℝ)) : ‖x.fst‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

def Smooth.up (F : Smooth E) : Smooth (WithLp 2 (E × ℝ)) where
  f x := F.f x.fst
  g x := toLp 2 (F.g x.fst,0)
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (F.grad x.fst).hasFDerivAt.comp x (fstL 2 ℝ E ℝ).hasFDerivAt using 1 <;> try rfl
    ext y
    simp [prod_inner_apply]
  lip x y := by
    change ‖toLp 2 (F.g x.fst,(0:ℝ))-toLp 2 (F.g y.fst,(0:ℝ))‖ ≤ _
    rw [← toLp_sub,Prod.mk_sub_mk,sub_zero,up_norm]
    exact (F.lip _ _).trans (fst_le (x-y))

lemma PL.up {F : Smooth E} {p : ℝ} (pl : PL F p) : PL F.up p := by
  intro x
  change 2*p*F.f x.fst ≤ ‖toLp 2 (F.g x.fst,(0:ℝ))‖^2
  rw [up_norm]
  exact pl _

def up_axes (x : E) (hx : 0 < ‖x‖) : Axes (WithLp 2 (E × ℝ)) where
  e := ‖x‖⁻¹ • toLp 2 (x,0)
  u := toLp 2 (0,1)
  en := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),up_norm,inv_mul_cancel₀ hx.ne']
  un := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖(0:E)‖^2+‖(1:ℝ)‖^2=1^2
    simp
  eu := by rw [real_inner_smul_left,prod_inner_apply];simp

namespace Pattern
variable {a d r w c : ℝ} (C : Pattern a d r) (D : Axes E)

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

lemma step_axes {F : Smooth E} {x : E} (pl : PL F (a/(1+a))) (hw : 0 < w)
    (hm : w ≤ ‖F.g x‖) (hv : 2*a*F.f x = w^2+a*‖F.g x‖^2)
    (hc : 0 < c) (hg : c • C.g D w = F.g x) :
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x := by
  rw [← hg] at hm
  obtain ⟨U,hU,h1,h2⟩ := C.finish D hw hc hm
  exact step_of_barrier_eq (C.barrier D hw hc) (C.terminal D hw hc) hg C.step
    (C.time_le hw) (C.length_stop hw) hU h1 (C.final_r w) h2 hv pl

include C in
theorem positive {F : Smooth E} (pl : PL F (a/(1+a))) (x : E) :
    PositiveBound a d r F x := by
  intro w hw hm hv
  have hg := hw.trans_le hm
  let D := up_axes (F.g x) hg
  let c := ‖F.g x‖/(M C.z*w)
  have hc : 0 < c := div_pos hg (mul_pos (Mpos _) hw)
  let y := toLp 2 (x,(0:ℝ))
  have eq : ‖F.up.g y‖ = ‖F.g x‖ := up_norm _
  have hj : c • C.g D w = F.up.g y := by
    change c • (M C.z*w) • ‖F.g x‖⁻¹ • toLp 2 (F.g x,(0:ℝ)) = toLp 2 (F.g x,(0:ℝ))
    rw [smul_smul,show c*(M C.z*w) = ‖F.g x‖ from
      div_mul_cancel₀ _ (mul_pos (Mpos _) hw).ne',smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
  exact C.step_axes D pl.up hw (x:=y) (by rw [eq];exact hm) (by rw [eq];exact hv) hc hj

include C

/-- Apply the positive-excess estimate to smooth quadratics of curvature s. -/
lemma quad_bound {s : ℝ} (hs : a/(1+a) ≤ s) (hs' : s < 1) :
    (1-(1+d)*s)^2 ≤ r^2 := by
  have ha := C.pos
  have hs0 := (show 0 < a/(1+a) by positivity).trans_le hs
  let F := quad ℝ hs0.le hs'.le
  have hp : PL F (a/(1+a)) := quad_pl _ _ hs
  have h1 : 2*a*F.f 1 = a*s := by
    change 2*a*(s/2*‖(1:ℝ)‖^2) = _
    rw [norm_one]
    ring
  have h2 : ‖F.g 1‖ = s := by
    change ‖s • (1:ℝ)‖ = _
    rw [smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_pos hs0]
  let w := √(a*s*(1-s))
  have hw : 0 < w := Real.sqrt_pos.mpr (mul_pos (mul_pos ha hs0) (sub_pos.mpr hs'))
  have hv : 2*a*F.f 1 = w^2 + a*‖F.g 1‖^2 := by
    rw [h1,h2,show w ^ 2 = _ from Real.sq_sqrt (Real.sqrt_pos.mp hw).le]
    ring
  have hm : w ≤ ‖F.g 1‖ := by
    apply (sq_le_sq₀ hw.le (norm_nonneg _)).mp
    have hh := hp 1
    field_simp at hh
    linarith only [hh,hv]
  have hx := C.positive hp 1 w hw hm hv
  have he : F.f (1-(1+d) • F.g 1) = (1-(1+d)*s)^2*F.f 1 := quad_step _ _ _ _
  rw [he] at hx
  have hf : 0 < F.f 1 := by
    change 0 < s/2 * ‖(1:ℝ)‖^2
    rw [norm_one]
    positivity
  exact le_of_mul_le_mul_right hx hf

lemma d_bound : d^2 ≤ r^2 := by
  have ha := C.pos
  have hp : a/(1+a) < 1 := by rw [div_lt_iff₀ (by positivity)];linarith
  have h : ContinuousAt (fun s => (1-(1+d)*s)^2) (1:ℝ) := by fun_prop
  have eq : (1-(1+d)*(1:ℝ))^2=d^2 := by ring
  rw [← eq]
  apply le_of_tendsto (h.continuousWithinAt (s:=Iio 1))
  filter_upwards [Ioo_mem_nhdsLT hp] with s hs
  exact C.quad_bound hs.1.le hs.2

theorem step_bound {F : Smooth E} (pl : PL F (a/(1+a))) {x : E} (hf : 0 ≤ F.f x) :
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x :=
  of_positive C.pos ⟨C.step,C.step'⟩ C.d_bound pl hf (C.positive pl x)

#print axioms step_bound
end Pattern
end PL01
