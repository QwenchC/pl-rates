import Papers.GaussLocal
/-! Preservation of the PL inequality, uniqueness and curvature. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

variable [CompleteSpace E] {F : Smooth E} {p q R s ℓ : ℝ} {x y o : E}

structure Good (F : Smooth E) (q ℓ : ℝ) : Prop where
  pl : PL F q
  low : Strong F ℓ
  nn : ∀ z, 0 ≤ F.f z
  unique : ∃! z, F.f z = 0
  analytic : ∀ z, AnalyticAt ℝ F.f z

def normalized (F : Smooth E) (s : ℝ) :=
  (smooth F s).subtract (sInf (range (smooth F s).f))

omit [CompleteSpace E] in
lemma small (hR : 0 < R) (hq : 0 < q) (hp : q < p) :
    ∀ᶠ s : ℝ in 𝓝 0, (p+1)*slopeErr E s < (p-q)*R ∧
      2*p*slopeErr E s < (p-q)/2*(p*R) ∧
      2*p*q*valueErr E s < (p-q)/2*(p*R)^2 ∧
      2*valueErr E s < p/2*R^2 := by
  have ha := hq.trans hp
  have hb := sub_pos.mpr hp
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
  all_goals
    apply ContinuousAt.eventually_lt
    · first | unfold slopeErr;fun_prop | unfold valueErr;fun_prop
    · exact continuousAt_const
    · first | unfold slopeErr | unfold valueErr
      simp
      positivity

lemma preservation (B : Basin F p o) (hl : Strong F ℓ) (hq : 0 < q) (hp : q < p) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Good (normalized F s) q ℓ ∧
      sInf (range (smooth F s).f) ∈ Icc 0 (valueErr E s) := by
  obtain ⟨L,hL,hloc⟩ := B.inner
  let R := L/2
  have hr : 0 < R := half_pos hL
  rw [show L=2*R by unfold R; ring] at hloc
  filter_upwards [self_mem_nhdsWithin, (small (E:=E) hr hq hp).filter_mono nhdsWithin_le_nhds]
    with s hs h
  let G := smooth F s
  obtain ⟨u,hu,hm⟩ := (isCompact_closedBall o R).exists_isMinOn
    (nonempty_closedBall.mpr hr.le) G.cont_f.continuousOn
  have h0 : G.f u ≤ G.f o := isMinOn_iff.mp hm o (mem_closedBall_self hr.le)
  have hu' : G.f u ≤ valueErr E s := h0.trans (by
    simpa only [B.zero,sub_zero] using (abs_le.mp (value_bound_uniform F s o)).2)
  have hu0 : 0 ≤ G.f u := integral_nonneg fun t => B.nonneg _
  have ha (x : E) (hx : R ≤ ‖x-o‖) : G.f u < G.f x := by
    have hx' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx 2)
      (half_pos B.pos).le).trans (B.low x)
    change (smooth F s).f u < (smooth F s).f x
    linarith only [hu',h.2.2.2,hx',(abs_le.mp (value_bound_uniform F s x)).1]
  have hmin (x : E) : G.f u ≤ G.f x := by
    rcases le_total ‖x-o‖ R with hx|hx
    · exact isMinOn_iff.mp hm x (by rwa [mem_closedBall,dist_eq_norm])
    exact (ha x hx).le
  have he : sInf (range G.f) = G.f u :=
    (show IsLeast (range G.f) (G.f u) from ⟨mem_range_self _,by
      rintro _ ⟨x,rfl⟩
      exact hmin x⟩).csInf_eq
  change Good (G.subtract (sInf (range G.f))) _ _ ∧ sInf (range G.f) ∈ _
  rw [he]
  rw [mem_closedBall,dist_eq_norm] at hu
  refine ⟨⟨?_,?_,fun x => sub_nonneg.mpr (hmin x),?_,?_⟩,hu0,hu'⟩
  · intro x
    change 2*q*(G.f x-G.f u) ≤ ‖G.g x‖^2
    rcases le_total R ‖x-o‖ with hx|hx
    · have hf : 2*q*G.f x ≤ ‖G.g x‖^2 := far B hq hp hr h.2.1.le h.2.2.1.le hx
      linarith only [hf,mul_nonneg hq.le hu0]
    exact strong_pair (F:=G) hq (inside hr B.pos hloc hx hu h.1.le)
  · intro x y
    change val F s x - G.f u + ⟪grad F s x,y-x⟫ + _ ≤ val F s y - G.f u
    linarith only [curvature F s hl x y]
  · have hg : G.g u=0 := grad_zero (G.subtract (G.f u)) (fun x => sub_nonneg.mpr (hmin x))
      (v:=u) (sub_self _)
    refine ⟨u,sub_self _,fun y hy => ?_⟩
    have he' : G.f y=G.f u := sub_eq_zero.mp hy
    have hy' : ‖y-o‖ ≤ R := le_of_not_gt (fun h' => (ha y h'.le).ne he'.symm)
    have hh : G.f u + ⟪G.g u,y-u⟫ + q/2*‖y-u‖^2 ≤ G.f y := inside hr B.pos hloc hu hy' h.1.le
    rw [hg,inner_zero_left,add_zero,he'] at hh
    by_contra hne
    exact (lt_add_of_pos_right _ (mul_pos (half_pos hq)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))))).not_ge hh
  · intro z
    exact (analytic F s (show 0 < s from hs).ne' z).sub analyticAt_const

end PL01.Family.Gauss
