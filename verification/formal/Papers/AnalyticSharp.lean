import Papers.RaiseFixed
/-! Sharpness within the analytic class on the plane, with a unique minimizer. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Gauss
variable {h p ℓ d c s : ℝ} {κ : Param} {N : ℕ}

def ratios (K : Smooth Plane → Prop) (p ℓ h : ℝ) (N : ℕ) : Set ℝ :=
  {r | ∃ (G : Smooth Plane) (x : Plane), PL G p ∧ Strong G ℓ ∧ (∀ u, 0 ≤ G.f u) ∧
    (∃! u, G.f u=0) ∧ K G ∧ 0 < G.f x ∧ r = G.f ((step G h)^[N] x) / G.f x}

def realAnalytic (G : Smooth Plane) := ∀ x, AnalyticAt ℝ G.f x

lemma gap_member (hd : 0 < d) (hd' : d < boundary κ)
    (hc : c < (factor κ (1+d)^2)^N) :
    ∃ r ∈ ratios realAnalytic κ.p κ.lower (1+d) N, c < r := by
  obtain ⟨k,hp,hl,hd'',ht⟩ := Raise.improve κ hd hd' N hc
  obtain ⟨C⟩ := middle_pattern k hd hd''
  let z := C.iteratePt axes 0
  let D := C.cutTail axes N
  have hz : 0 < (C.finite axes N).f z := by
    unfold z
    rw [(C.finite_hit axes (Nat.zero_le N)).2]
    have := k.ha
    positivity
  have hr : c*(C.finite axes N).f z < (C.finite axes N).f
      ((step (C.finite axes N) (1+d))^[N] z) := by
    unfold z
    rw [C.finite_ratio]
    exact mul_lt_mul_of_pos_right ht hz
  have hs : Strong (C.finite axes N) κ.lower := hl ▸ D.trace.objective_lower
  obtain ⟨G,g,hg,he⟩ := approximate D.basin hs κ.pl_pos hp N hz hr
  exact ⟨_,⟨G,z,g.pl,g.low,g.nn,g.unique,g.analytic,hg,rfl⟩,(lt_div_iff₀ hg).mpr he⟩

lemma quadratic (H : Valid p ℓ) (hs : p ≤ s) (hs' : s ≤ 1) :
    ((1-h*s)^2)^N ∈ ratios realAnalytic p ℓ h N := by
  have ha := H.hp.trans_le hs
  let Q := quad Plane ha.le hs'
  have he (n : ℕ) : Q.f ((step Q h)^[n] axes.e) = ((1-h*s)^2)^n*Q.f axes.e := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh (v : Plane) : Q.f (step Q h v) = (1-h*s)^2*Q.f v := quad_step _ _ _ _
      rw [Function.iterate_succ_apply',hh,ih,pow_succ' ((1-h*s)^2),mul_assoc]
  have hx : 0 < Q.f axes.e := by
    change 0 < s/2*‖axes.e‖^2
    rw [axes.en]
    positivity
  refine ⟨Q,axes.e,quad_pl _ _ hs,strong_quad _ _ (H.hl'.trans hs),?_,?_,?_,hx,
    (eq_div_iff hx.ne').mpr (he N).symm⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2
    positivity
  · refine ⟨0,by change s/2*‖(0:Plane)‖^2=0; simp,fun y hy => ?_⟩
    change s/2*‖y‖^2=0 at hy
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left (half_pos ha).ne'))
  · intro u
    exact analyticAt_const.mul (analytic_sq u)

lemma fallback (H : Valid p ℓ) (h : ℝ) (N : ℕ) :
    (scRate p h)^N ∈ ratios realAnalytic p ℓ h N := by
  unfold scRate
  rcases le_total (h-1) (1-p*h) with he|he
  · rw [max_eq_left he,mul_comm p h]
    exact quadratic H le_rfl H.hp'
  rw [max_eq_right he,show (h-1)^2=(1-h*1)^2 by ring]
  exact quadratic H H.hp' le_rfl

lemma approach (H : Valid p ℓ) (hc : c < rate p ℓ h ^ N) :
    ∃ r ∈ ratios realAnalytic p ℓ h N, c < r := by
  rcases le_or_gt h 0 with hh|hh
  · rw [rate,ite_eq_left hh] at hc
    exact ⟨_,quadratic H H.hp' le_rfl,by simpa using hc⟩
  by_cases hi : Interior p ℓ
  · by_cases hg : 1 < h ∧ h < 1+boundary (param hi)
    · rw [rate_interior hi hh] at hc
      have hd := sub_pos.mpr hg.1
      have hd' : h-1 < boundary (param hi) := by linarith only [hg.2]
      have he := gap_member hd hd' (N:=N) (c:=c) (by rwa [add_sub_cancel])
      rwa [add_sub_cancel,param_p,param_lower] at he
    rw [← gap_other hi hh (by by_contra! hx;exact hg hx)] at hc
    exact ⟨_,fallback H h N,hc⟩
  rw [rate,ite_eq_right hh.not_ge,dite_eq_right hi] at hc
  exact ⟨_,fallback H h N,hc⟩

theorem universal_sup (K : Smooth Plane → Prop) (hK : ∀ G, realAnalytic G → K G)
    (H : Valid p ℓ) (h : ℝ) (N : ℕ) :
    IsLUB (ratios K p ℓ h N) (rate p ℓ h^N) := by
  constructor
  · rintro _ ⟨G,x,hp,hl,hn,_,_,hx,rfl⟩
    exact (div_le_iff₀ hx).mpr ((exact_rate H h).upper G hp hl hn x N)
  intro c hc
  by_contra! he
  obtain ⟨r,⟨G,x,hp,hl,hn,hu,hg,hx,hr⟩,hlt⟩ := approach H he
  exact hlt.not_ge (hc (show r ∈ ratios K p ℓ h N from
    ⟨G,x,hp,hl,hn,hu,hK _ hg,hx,hr⟩))

theorem analytic_sup (H : Valid p ℓ) (h : ℝ) (N : ℕ) :
    IsLUB (ratios realAnalytic p ℓ h N) (rate p ℓ h^N) :=
  universal_sup _ (fun _ a => a) H h N

theorem smooth_sup (H : Valid p ℓ) (h : ℝ) (N : ℕ) (n : WithTop ℕ∞) :
    IsLUB (ratios (fun G => ContDiff ℝ n G.f) p ℓ h N) (rate p ℓ h^N) :=
  universal_sup _ (fun _ a => contDiff_iff_contDiffAt.mpr fun x => (a x).contDiffAt) H h N

end PL01.Family.Gauss
