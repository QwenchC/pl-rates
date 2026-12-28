import PL01.Vary
/-! The sharp supremum in the class of infinitely differentiable objectives. -/
open Set Real Filter InnerProductSpace
open scoped ContDiff Topology
noncomputable section
namespace PL01
variable {a d p h c s : ℝ} {N : ℕ}

lemma smooth_quad (hs : 0 < s) (hs' : s ≤ 1) (hp : p ≤ s) (h : ℝ) (N : ℕ) :
    ((1-h*s)^2)^N ∈ SmoothRatios p h N := by
  let G := quad Plane hs.le hs'
  have hx : 0 < G.f axes.e := by
    change 0 < s/2*‖axes.e‖^2
    rw [axes.en]
    positivity
  refine ⟨G,axes.e,contDiff_const.mul (contDiff_id.norm_sq ℝ),quad_pl _ _ hp,?_,?_,hx,?_⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2
    positivity
  · exact ⟨0,by change s/2*‖(0:Plane)‖^2 = 0;simp⟩
  · symm
    apply (div_eq_iff hx.ne').mpr
    induction N with
    | zero => simp
    | succ n ih =>
      have he (u : Plane) : G.f (step G h u) = (1-h*s)^2*G.f u :=
        quad_step hs.le hs' u h
      rw [Function.iterate_succ_apply',he,ih,pow_succ' ((1-h*s)^2) n,mul_assoc]

lemma approach (ha : 0 < a) (hd : 0 < d) (hd' : d < boundary a)
    (hc : 0 ≤ c) (ht : c < (factor a (1+d)^2)^N) :
    ∃ y ∈ SmoothRatios (a/(1+a)) (1+d) N, c < y := by
  have hb : ContinuousAt boundary a := by unfold boundary A;fun_prop (disch:=positivity)
  have hl := ((factor_sq_right ha hd hd').pow N).eventually (lt_mem_nhds ht)
  have hh : ∀ᶠ x in 𝓝[>] a, d < boundary x := hb.continuousWithinAt.eventually (lt_mem_nhds hd')
  obtain ⟨x,hx,hx',hv⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[>] a, a < x from self_mem_nhdsWithin) (hh.and hl)).exists
  have hx0 : 0 < x := ha.trans hx
  obtain ⟨C⟩ := middle_pattern hx0 hd hx'
  let z := C.iteratePt axes 0
  let G := C.finite axes N
  have B : Basin G (x/(1+x)) (C.cutTail axes N).endPt := (C.cutTail axes N).basin
  have hz : 0 < G.f z := by
    unfold G z
    rw [(C.finite_hit axes (Nat.zero_le N)).2,pow_zero,one_mul]
    positivity
  refine B.approx (pl_ratio ha).1 (stronger ha hx) hz hc ?_
  unfold G z
  rw [C.finite_ratio]
  exact mul_lt_mul_of_pos_right hv hz

lemma smooth_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : Smooth E} (hg : ContDiff ℝ ∞ G.f) : Differentiable ℝ G.g := by
  rw [← gradient_eq G.grad]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.differentiable.comp
    ((hg.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero)

lemma smooth_outer (hp : 0 < p) (hp' : p < 1)
    (ho : h ≤ 1 ∨ 1+boundary (p/(1-p)) ≤ h) (N : ℕ) :
    (rate p h)^N ∈ SmoothRatios p h N := by
  have ha := div_pos hp (sub_pos.mpr hp')
  rcases ho with hh|hh
  · rw [rate,factor,ite_eq_left hh,convert_p hp hp',mul_comm p h]
    exact smooth_quad hp hp'.le le_rfl h N
  · rw [rate,factor_high ha (by linarith only [hh]),
      show (h-1)^2=(1-h*1)^2 by ring]
    exact smooth_quad zero_lt_one le_rfl hp'.le h N

/-- At every fixed horizon the sharp worst-case *supremum* is unchanged by
imposing infinite differentiability, even if only planar functions attaining 0 are used. -/
theorem smooth_supremum (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2) (N : ℕ) :
    IsLUB (SmoothRatios p h N) ((rate p h)^N) := by
  constructor
  · rintro _ ⟨G,z,_,pl,hn,_,hz,rfl⟩
    exact (div_le_iff₀ hz).mpr ((exact_rate hp hp' hh hh').upper G pl hn z N)
  · intro c hc
    by_cases ho : h ≤ 1 ∨ 1+boundary (p/(1-p)) ≤ h
    · exact hc (smooth_outer hp hp' ho N)
    push Not at ho
    have h0 : 0 ≤ c := le_trans (by positivity) (hc (smooth_quad hp hp'.le le_rfl h N))
    by_contra! ht
    rw [rate,← add_sub_cancel 1 h] at ht
    obtain ⟨y,hy,hy'⟩ := approach (div_pos hp (sub_pos.mpr hp')) (sub_pos.mpr ho.1)
      (by linarith only [ho.2]) h0 ht
    rw [add_sub_cancel,convert_p hp hp'] at hy
    exact hy'.not_ge (hc hy)

/-- For positive horizons this supremum is attained exactly on the two outer branches. -/
theorem smooth_attainment (hp : 0 < p) (hp' : p < 1) (hN : 0 < N) :
    (rate p h)^N ∈ SmoothRatios p h N ↔ h ≤ 1 ∨ 1+boundary (p/(1-p)) ≤ h := by
  refine ⟨?_,fun ho => smooth_outer hp hp' ho N⟩
  rintro ⟨G,z,hg,pl,hn,_,hz,he⟩
  by_contra! hm
  exact (strict_N hp hp' hm.1 hm.2 pl hn hz (smooth_diff hg z) hN).ne
    ((eq_div_iff hz.ne').mp he).symm

#print axioms smooth_supremum
#print axioms smooth_attainment
end PL01
