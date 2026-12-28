import PL01.Track
/-! If a true gradient step saturates a comparison ending on the arc,
the obstacle has no slack at its endpoint. No compactness of balls is used. -/
open Set Filter Real Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Barrier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : E} {a w τ c b₀ d ε s κ : ℝ}
variable (C : Barrier g a w τ c b₀)

def prefixArc (hs : 0 < s) (hs' : s ≤ τ) : Barrier g a w s c b₀ where
  pos := C.pos
  time := hs
  stop := C.wt ⟨hs,hs'⟩
  scale := C.scale
  base := C.base
  Z := C.Z
  T := C.T
  B := C.B
  q := C.q
  size t h := C.size t ⟨h.1,h.2.trans hs'⟩
  speed t h := C.speed t ⟨h.1,h.2.trans hs'⟩
  curve t h := C.curve t ⟨h.1,h.2.trans hs'⟩
  edge t h := C.edge t ⟨h.1,h.2.trans hs'⟩
  Bpos t h := C.Bpos t ⟨h.1,h.2.trans hs'⟩
  Bsq t h := C.Bsq t ⟨h.1,h.2.trans hs'⟩
  Bder t h := C.Bder t ⟨h.1,h.2.trans hs'⟩
  Tder t h := C.Tder t ⟨h.1,h.2.trans hs'⟩
  qbound t h := C.qbound t ⟨h.1,h.2.trans hs'⟩
  qder t h := C.qder t ⟨h.1,h.2.trans hs'⟩

def cost (s κ : ℝ) := κ*(A a*s^2/C.B τ^3)

lemma cost_pos (hs : 0 < s) (hk : 0 < κ) : 0 < C.cost s κ := by
  have hA := apos C.pos
  have hB := C.Bpos τ ⟨C.time,le_rfl⟩
  unfold cost
  positivity

lemma Bmono {t : ℝ} (ht : t ∈ Ioc (0:ℝ) τ) : C.B t ≤ C.B τ := by
  have ht' := C.time
  have hA := apos C.pos
  apply (sq_le_sq₀ (C.Bpos t ht).le (C.Bpos τ ⟨ht',le_rfl⟩).le).mp
  rw [C.Bsq t ht,C.Bsq τ ⟨ht',le_rfl⟩]
  have hw : 0 < 2*w-a*t-a*τ := by linarith only [C.stop,C.wt ht]
  linarith only [mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr ht.2)) hw.le]

def below (g u : E) (a w κ t : ℝ) : Prop :=
  2*⟪g,u⟫-1/2*‖u‖^2 ≤ -2*w*t+a*t^2-κ*t^2

lemma strict_pot (Y : Walk g a w τ ε) (he : 0 < ε)
    (hs : 0 < s) (hs' : s < τ) (hk : 0 < κ)
    (hov : ∀ t ∈ Icc s τ, below g (Y.Y t) a w κ t) :
    C.potential Y τ ≤ (1-c^2)*primitive a w b₀ τ (C.B τ) + ε*(1/(a*w))*τ -
      C.cost s κ*(τ-s) := by
  let J (t : ℝ) := (1-c^2)*primitive a w b₀ t (C.B t) + ε*(1/(a*w))*s - C.cost s κ*(t-s)
  have derJ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) τ) :
      HasDerivAt J ((1-c^2)*(b₀^2/C.B t^3)-C.cost s κ) t := by
    unfold J
    simpa only [mul_one,Pi.sub_def] using (((C.primitive_der ht).const_mul
      (1-c^2)).add_const (ε*(1/(a*w))*s)).sub
      (((hasDerivAt_id' t).sub_const s).const_mul (C.cost s κ))
  have hstart : C.potential Y s ≤ J s := by
    simp only [J,sub_self,mul_zero,sub_zero]
    exact (C.prefixArc hs hs'.le).comparison (Y:=Y) hs'.le he
  have sub : Icc s τ ⊆ Icc (0:ℝ) τ := Icc_subset_Icc hs.le le_rfl
  have hmem {t : ℝ} (ht : t ∈ Icc s τ) : t ∈ Ioc (0:ℝ) τ := ⟨hs.trans_le ht.1,ht.2⟩
  let V (t : ℝ) := rateExpr g (C.T t) (C.Z t) (Y.Y t-C.Z t) (Y.V t-C.T t) (C.B t) a (C.q t)
  let D (t : ℝ) := (1-c^2)*(b₀^2/C.B t^3)-C.cost s κ
  have pd (t : ℝ) (ht : t ∈ Icc s τ) :
      HasDerivWithinAt (C.potential Y) (V t) (Icc s τ) t :=
    (C.pot_der Y le_rfl (hmem ht)).mono sub
  have jd (t : ℝ) (ht : t ∈ Icc s τ) : HasDerivWithinAt J (D t) (Icc s τ) t :=
    (derJ t (hmem ht)).hasDerivWithinAt
  have hm (t : ℝ) (ht : t ∈ Icc s τ) : V t ≤ D t := by
    have ho := hov t ht
    unfold below at ho
    rw [sub_eq_add_neg _ (κ*t^2),← neg_mul] at ho
    have hb := C.Bpos _ (hmem ht)
    have ht' := C.Bmono (hmem ht)
    have ha := apos C.pos
    have heq : C.cost s κ ≤ κ*(A a*t^2/C.B t^3) := by
      have h := ht.1
      unfold cost
      gcongr
    unfold V D
    exact (diff_bound hb C.pos (C.Bsq _ (hmem ht)) (C.speed _ (hmem ht)) (Y.speed t (sub ht))
      (C.edge _ (hmem ht)) ho).trans (by linarith only [heq])
  refine (compare_Icc hstart pd jd hm τ (right_mem_Icc.mpr hs'.le)).trans ?_
  have ha := C.pos
  have hw := C.wpos
  unfold J
  exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs'.le (by positivity))) le_rfl

lemma strict_distance (E : C.EndData d) (Y : Walk g a w τ ε) (he : 0 < ε)
    (hs : 0 < s) (hs' : s < τ) (hk : 0 < κ)
    (hov : ∀ t ∈ Icc s τ, below g (Y.Y t) a w κ t) :
    ‖Y.Y τ+d • g‖^2 ≤ ‖C.Z τ+d • g‖^2 + ε*E.err - E.l*C.cost s κ*(τ-s) := by
  let e := Y.Y τ-C.Z τ
  have ht : τ ∈ Icc (0:ℝ) τ := ⟨C.time.le,le_rfl⟩
  have h1 := C.strict_pot Y he hs hs' hk hov
  have h2 : 2*⟪g-(1/2:ℝ) • C.Z τ,e⟫ ≤ (1-c^2)*(-2*w*τ+a*τ^2)+1/2*‖e‖^2+ε*τ^2 := by
    unfold e
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (Y.Y τ) (C.Z τ)]
    linarith only [C.edge τ ⟨C.time,le_rfl⟩, Y.obs τ ht]
  have hd : ‖Y.Y τ+d • g‖^2 =
      ‖C.Z τ+d • g‖^2 + 2*⟪C.Z τ+d • g,e⟫ + ‖e‖^2 := by
    rw [← norm_add_sq_real,show C.Z τ+d • g+e = Y.Y τ+d • g by unfold e; abel]
  rw [hd]
  rw [E.vector,inner_add_left,
      real_inner_smul_left,real_inner_smul_left (g-(1/2:ℝ) • C.Z τ) e E.j]
  change 2*⟪(C.B τ)⁻¹ • C.T τ,e⟫+C.q τ/C.B τ*‖e‖^2 ≤ _ at h1
  unfold EndData.err
  linarith only [mul_le_mul_of_nonneg_left h1 E.lp, mul_le_mul_of_nonneg_left h2 E.jp,
    congrArg (fun x => x*‖e‖^2) E.slope, congrArg (fun x => (1-c^2)*x) E.cancel]


lemma slack_interval {u : E} (hτ : 0 < τ)
    (Y : ∀ n, Walk g a w τ (eps n))
    (hl : Tendsto (fun n => (Y n).Y τ) atTop (𝓝 u))
    (h : 2*⟪g,u⟫-1/2*‖u‖^2 < -2*w*τ+a*τ^2) :
    ∃ s κ : ℝ, 0 < s ∧ s < τ ∧ 0 < κ ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc s τ, below g ((Y n).Y t) a w κ t := by
  let κ := (-2*w*τ+a*τ^2-(2*⟪g,u⟫-1/2*‖u‖^2))/(2*τ^2)
  have hk : 0 < κ := div_pos (sub_pos.mpr h) (by positivity)
  have he : κ*(2*τ^2) = -2*w*τ+a*τ^2-(2*⟪g,u⟫-1/2*‖u‖^2) := div_mul_cancel₀ _ (by positivity)
  have hx : ∀ᶠ p : ℝ × E in 𝓝 (τ,u),
      2*⟪g,p.2⟫-1/2*‖p.2‖^2 < -2*w*p.1+a*p.1^2-κ*p.1^2 := by
    apply (show Continuous (fun p : ℝ × E => 2*⟪g,p.2⟫-1/2*‖p.2‖^2) by fun_prop).continuousAt.tendsto.eventually_lt
      (show Continuous (fun p : ℝ × E => -2*w*p.1+a*p.1^2-κ*p.1^2) by fun_prop).continuousAt.tendsto
    dsimp
    linarith only [h,he]
  obtain ⟨δ,hδ,loc⟩ := Metric.eventually_nhds_iff.mp hx
  let s := max (τ/2) (τ-δ/3)
  have hs : 0 < s := lt_max_of_lt_left (by linarith)
  have hs' : s < τ := max_lt (by linarith) (by linarith)
  refine ⟨s,κ,hs,hs',hk,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hl (δ/3) (by positivity)] with n hn
  intro t ht
  have hh : τ-t ≤ δ/3 := by linarith only [ht.1,show τ-δ/3 ≤ s from le_max_right _ _]
  have hdist := (Y n).dist (show t ∈ Icc (0:ℝ) τ from ⟨hs.le.trans ht.1,ht.2⟩)
    (right_mem_Icc.mpr hτ.le) ht.2
  apply le_of_lt (@loc (t,(Y n).Y t) ?_)
  rw [Prod.dist_eq]
  apply max_lt
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith
  · refine lt_of_le_of_lt (dist_triangle _ ((Y n).Y τ) _) ?_
    rw [dist_comm _ ((Y n).Y τ),dist_eq_norm]
    linarith

lemma touch_end (D : C.EndData d) (hlp : 0 < D.l)
    (Y : ∀ n, Walk g a w τ (eps n)) {u : E}
    (hl : Tendsto (fun n => (Y n).Y τ) atTop (𝓝 u))
    (he : ‖C.Z τ+d • g‖^2 ≤ ‖u+d • g‖^2) :
    -2*w*τ+a*τ^2 ≤ 2*⟪g,u⟫-1/2*‖u‖^2 := by
  by_contra! h
  obtain ⟨s,κ,hs,hs',hk,hov⟩ := slack_interval C.time Y hl h
  have hc := C.cost_pos hs hk
  have lt : Tendsto (fun n => ‖(Y n).Y τ+d • g‖^2) atTop (𝓝 (‖u+d • g‖^2)) :=
    (hl.add_const (d • g)).norm.pow 2
  have ht : Tendsto (fun n => ‖C.Z τ+d • g‖^2+eps n*D.err-D.l*C.cost s κ*(τ-s))
      atTop (𝓝 (‖C.Z τ+d • g‖^2-D.l*C.cost s κ*(τ-s))) := by
    simpa using ((eps_lim.mul_const D.err).const_add (‖C.Z τ+d • g‖^2)).sub_const
      (D.l*C.cost s κ*(τ-s))
  have hn := le_of_tendsto_of_tendsto lt ht (hov.mono (fun n hn =>
    C.strict_distance D (Y n) (eps_pos n) hs hs' hk hn))
  linarith only [he,hn,mul_pos (mul_pos hlp hc) (sub_pos.mpr hs')]

#print axioms touch_end
end PL01.Barrier
