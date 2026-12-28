import PL01.Stationary
/-! In the open strict-gap regime a finite positive-step maximum
requires a point at which the gradient is not Fréchet differentiable. -/
open Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a w s d r c τ b₀ U h p : ℝ} {g : E}

lemma Barrier.EndData.positive {C : Barrier g a w τ c b₀} (D : C.EndData d) : 0 < D.l := by
  rcases D.lp.eq_or_lt with he|he
  · have hs := D.slope
    rw [← he,zero_mul] at hs
    linarith only [hs,D.jp]
  exact he

lemma Pattern.finish_tight (C : Pattern a d r) (D : Axes E)
    (hw : 0 < w) (hc : 0 < c) (hm : w ≤ ‖c • C.g D w‖) :
    ∃ U : ℝ, 0 < U ∧ ‖(C.barrier D hw hc).Z (C.time w)+d • c • C.g D w‖^2 ≤ U^2 ∧
      U+(C.length w-C.time w) ≤ r*‖c • C.g D w‖ ∧
      (U+(C.length w-C.time w) = r*‖c • C.g D w‖ →
        C.time w=C.length w ∨ w = ‖c • C.g D w‖) := by
  have hr := C.rpos
  have hp := C.tangent
  rw [C.terminal_norm D hw hc,norm_smul,Real.norm_eq_abs,abs_of_pos hc,C.gnorm D hw,
      length,add_sub_cancel_left]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,C.gnorm D hw] at hm
  rcases mul_eq_zero.mp C.flat with h|h
  · rw [h,Mzero,one_mul] at hm ⊢
    have he := congrArg (fun x => x*(c*w)) C.end₁
    refine ⟨c*C.P*w,by positivity,le_of_eq (by ring),
      by linarith only [he,mul_le_mul_of_nonneg_left hm C.extra],?_⟩
    intro hh
    have hu : C.Δ*(w-c*w) = 0 := by linarith only [he,hh]
    rcases mul_eq_zero.mp hu with h'|h'
    · left;rw [h',zero_mul,add_zero]
    exact Or.inr (sub_eq_zero.mp h')
  · have hmz := Mpos C.z
    refine ⟨r*(c*(M C.z*w)),by positivity,le_of_eq ?_,by simp [h],by simp [h]⟩
    have hp' : C.P = r := by linarith only [C.end₁,h]
    simp only [hp',mul_pow,Msq]
    ring

variable [CompleteSpace E] {F : Smooth E} {x : E}

lemma exclude_tight
    (C : Barrier g a w τ c b₀) (D : C.EndData d) (hg : g = F.g x)
    (hd : 0 ≤ d) (hs : τ ≤ s) (hs' : a*s < w)
    (hU : 0 < U) (hu : ‖C.Z τ+d • g‖^2 ≤ U^2)
    (hr : w-a*s = r*w) (hr' : d < r) (hr1 : r < 1)
    (hfin : U+(s-τ) ≤ r*‖g‖)
    (hcases : U+(s-τ) = r*‖g‖ → τ=s ∨ w = ‖g‖)
    (hval : 2*a*F.f x = w^2+a*‖F.g x‖^2)
    (pl : PL F (a/(1+a))) (gap : |1-a/(1+a)*(1+d)| < r) (hG : 0 < ‖F.g x‖)
    (B : Attains F x (1+d) r) (hf : DifferentiableAt ℝ F.g x) : False := by
  subst g
  have ha := C.pos
  have hh := C.time
  have hr0 := hd.trans_lt hr'
  have hH := hf.hasFDerivAt
  obtain ⟨he,⟨T⟩⟩ := tight_of_bound ha hd (hh.trans_le hs) hs' hr hr0 hval pl B.2
    (add_nonneg hU.le (sub_nonneg.mpr hs)) hfin (K:=(1+(s-τ)/U)*D.err)
    (fun n Y => C.extend D (Y:=Y.toWalk) hs (eps_pos n) hU hu)
  rcases hcases he with ht|ht
  · subst s
    rw [sub_self,add_zero] at he
    have hv : endpoint F x d + d • F.g x = -F.g (PL01.step F (1+d) x) := by
      unfold endpoint; abel
    have hl : ‖C.Z τ+d • F.g x‖^2 ≤ ‖endpoint F x d+d • F.g x‖^2 := by
      rw [hv,norm_neg,T.norm,← he]
      exact hu
    have H := C.touch_end D D.positive (fun n => (T.paths n).toWalk) T.lim hl
    exact B.exclude_contact hH hd hr' hr1 hG T.norm (T.hessian ha hval hH H)
  · have heq : 2*(a/(1+a))*F.f x=‖F.g x‖^2 := by
      rw [ht] at hval
      field_simp
      linarith only [hval]
    exact B.exclude_active hH pl heq hG T.norm hr0 gap

lemma Smooth.up_der (hd : DifferentiableAt ℝ F.g x) :
    DifferentiableAt ℝ F.up.g (toLp 2 (x,(0:ℝ))) := by
  let y := toLp 2 (x,(0:ℝ))
  have h1 : DifferentiableAt ℝ (fun z : WithLp 2 (E × ℝ) => F.g z.fst) y :=
    hd.comp y (fstL 2 ℝ E ℝ).differentiableAt
  have h2 := h1.prodMk (differentiableAt_const (c:=(0:ℝ)))
  exact (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.differentiableAt.comp y h2

lemma Attains.up (B : Attains F x h r) : Attains F.up (toLp 2 (x,(0:ℝ))) h r :=
  ⟨fun z => B.1 z.fst,B.2⟩

lemma Pattern.no_derivative (C : Pattern a d r)
    (pl : PL F (a/(1+a))) (hf : DifferentiableAt ℝ F.g x)
    (hw : 0 < w) (hm : w ≤ ‖F.g x‖) (hv : 2*a*F.f x = w^2+a*‖F.g x‖^2)
    (hr : d < r) (gap : |1-a/(1+a)*(1+d)| < r)
    (B : Attains F x (1+d) r) : False := by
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
  obtain ⟨U,hU,h1,h2,h3⟩ := C.finish_tight D hw hc (by rw [hj,eq];exact hm)
  exact exclude_tight (F:=F.up) (x:=y) (C.barrier D hw hc) (C.terminal D hw hc)
    hj C.step (C.time_le hw) (C.length_stop hw) hU h1 (C.final_r w) hr C.rlt h2 h3
    (by rw [eq];exact hv) pl.up gap (by rw [eq];exact hg) B.up (Smooth.up_der hf)

lemma Pattern.strict (C : Pattern a d r)
    (pl : PL F (a/(1+a))) (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x)
    (hf : DifferentiableAt ℝ F.g x) (hr : d < r) (gap : |1-a/(1+a)*(1+d)| < r) :
    F.f (PL01.step F (1+d) x) < r^2*F.f x := by
  have ha := C.pos
  rcases (F.descent hn x).eq_or_lt with hv|hv
  · have hu := upper_quad F x (PL01.step F (1+d) x)
    rw [PL01.step,show x-(1+d) • F.g x-(x-F.g x) = -(d • F.g x) by module,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg C.step,mul_pow,hv] at hu
    unfold PL01.step
    linarith only [hu,mul_lt_mul_of_pos_right ((sq_lt_sq₀ C.step C.rpos.le).mpr hr) hx]
  · apply lt_of_le_of_ne (C.step_bound pl (hn x))
    intro he
    have B : Attains F x (1+d) r := ⟨fun y => C.step_bound pl (hn y),he⟩
    let w := Real.sqrt (2*a*F.f x-a*‖F.g x‖^2)
    have hp : 0 < 2*a*F.f x-a*‖F.g x‖^2 := by linarith only [mul_lt_mul_of_pos_left hv ha]
    have hw : 0 < w := Real.sqrt_pos.mpr hp
    have heq : 2*a*F.f x = w^2+a*‖F.g x‖^2 := by
      rw [show w^2 = _ from Real.sq_sqrt hp.le]
      ring
    have hm : w ≤ ‖F.g x‖ := by
      apply (sq_le_sq₀ hw.le (norm_nonneg _)).mp
      have hh := pl x
      field_simp at hh
      linarith only [heq,hh]
    exact C.no_derivative pl hf hw hm heq hr gap B

theorem strict_if_differentiable (hp : 0 < p) (hp' : p < 1) (hh : 1 < h)
    (hh' : h < 1+boundary (p/(1-p))) (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x)
    (hf : DifferentiableAt ℝ F.g x) : F.f (step F h x) < rate p h * F.f x := by
  have ha := div_pos hp (sub_pos.mpr hp')
  have hd := sub_pos.mpr hh
  obtain ⟨C⟩ := middle_pattern ha hd (by linarith only [hh'])
  rw [add_sub_cancel] at C
  have hm := middle_gap ha hh hh'
  rw [convert_p hp hp'] at hm
  have hr := (le_max_right _ _).trans_lt hm
  have hg : |1-p*h| < factor (p/(1-p)) h :=
    abs_lt.mpr ⟨by linarith only [hr,mul_lt_mul_of_pos_right hp' (zero_lt_one.trans hh)],
      (le_max_left _ _).trans_lt hm⟩
  have H := C.strict (F:=F) (by rw [convert_p hp hp']; exact pl) hn hx hf hr
    (by rw [convert_p hp hp',add_sub_cancel];exact hg)
  rw [add_sub_cancel] at H
  exact H

#print axioms strict_if_differentiable

theorem strict_N (hp : 0 < p) (hp' : p < 1) (hh : 1 < h)
    (hh' : h < 1+boundary (p/(1-p))) (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x)
    (hf : DifferentiableAt ℝ F.g x) {N : ℕ} (hN : 0 < N) :
    F.f ((step F h)^[N] x) < (rate p h)^N * F.f x := by
  have ht := strict_if_differentiable hp hp' hh hh' pl hn hx hf
  have hr : 0 < rate p h := lt_of_le_of_lt (sq_nonneg _) (strict_gap hp hp' hh hh')
  have h2 : h < 2 := by linarith only [hh',boundary_lt (div_pos hp (sub_pos.mpr hp'))]
  cases N with
  | zero => simp at hN
  | succ n =>
    rw [Function.iterate_succ_apply,pow_succ,mul_assoc]
    exact ((exact_rate hp hp' (zero_lt_one.trans hh) h2).upper F pl hn (step F h x) n).trans_lt
      (mul_lt_mul_of_pos_left ht (pow_pos hr n))

#print axioms strict_N
end PL01
