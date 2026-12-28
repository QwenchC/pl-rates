import Family.Path
/-!
A scaled barrier, allowing a comparison arc with a different initial gradient
norm. The dual integral cancels at a repeating endpoint.  The singular initial
point is controlled by an explicit t/B(t) estimate.
-/
open Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {κ : Param}

/-- L' = B₀²/B³.  This expression also covers B₀ = 0. -/
def primitive (κ : Param) (w b₀ t B : ℝ) : ℝ :=
  b₀*(w-b₀*(w-κ.a*t)/B)/(κ.a*b₀^2 + κ.A*w^2)

structure Barrier (g : E) (κ : Param) (w τ c b₀ : ℝ) where
  pos : 0 < κ.a
  time : 0 < τ
  stop : κ.a*τ < w
  scale : 0 < c
  base : 0 ≤ b₀
  Z : ℝ → E
  T : ℝ → E
  B : ℝ → ℝ
  q : ℝ → ℝ
  size : ∀ t ∈ Icc (0:ℝ) τ, ‖Z t‖ ≤ c*t
  speed : ∀ t ∈ Ioc (0:ℝ) τ, ‖T t‖ = c
  curve : ∀ t ∈ Ioc (0:ℝ) τ, HasDerivAt Z (T t) t
  edge : ∀ t ∈ Ioc (0:ℝ) τ,
    2*⟪g,Z t⟫ - κ.m*‖Z t‖^2 = c^2*(-2*w*t+κ.a*t^2)
  Bpos : ∀ t ∈ Ioc (0:ℝ) τ, 0 < B t
  Bsq : ∀ t ∈ Ioc (0:ℝ) τ, (B t)^2 = b₀^2+κ.A*t*(2*w-κ.a*t)
  Bder : ∀ t ∈ Ioc (0:ℝ) τ, HasDerivAt B (κ.A*(w-κ.a*t)/B t) t
  Tder : ∀ t ∈ Ioc (0:ℝ) τ, HasDerivAt (fun s => (B s)⁻¹ • T s)
    ((κ.A / (B t)^3) • (g-κ.m • Z t)) t
  qbound : ∀ t ∈ Ioc (0:ℝ) τ, q t*t ≤ 2
  qder : ∀ t ∈ Ioc (0:ℝ) τ, HasDerivAt (fun s => q s/B s)
    (-κ.m*(κ.A/(B t)^3) - (q t)^2/B t) t

lemma quad_error {B t w : ℝ} (ha : 0 < κ.a) (ht : 0 < t)
    (hs : κ.a*t < w) (hB : 0 < B) (hBs : κ.A*w*t ≤ B^2) :
    κ.A*t^2/B^3 ≤ 1/(min κ.A κ.a*w) := by
  have hA := κ.Apos
  have hw := (mul_pos ha ht).trans hs
  have hmin : 0 < min κ.A κ.a := lt_min κ.Apos κ.ha
  have hl : min κ.A κ.a*t ≤ B := by
    apply (sq_le_sq₀ (mul_pos hmin ht).le hB.le).mp
    calc
      _ = (min κ.A κ.a)*(min κ.A κ.a*t)*t := by ring
      _ ≤ κ.A*w*t := by
        have h1 := min_le_left κ.A κ.a
        have h2 := (mul_le_mul_of_nonneg_right (min_le_right κ.A κ.a) ht.le).trans hs.le
        gcongr
      _ ≤ _ := hBs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (min κ.A κ.a*t)*(κ.A*w*t) := by ring
    _ ≤ B*B^2 := by gcongr
    _ = _ := by ring

namespace Barrier
variable {g : E} {w τ c b₀ S ε : ℝ}
variable (C : Barrier g κ w τ c b₀)
include C
lemma wpos : 0 < w := (mul_pos C.pos C.time).trans C.stop
lemma wt {t : ℝ} (ht : t ∈ Ioc (0:ℝ) τ) : κ.a*t < w :=
  (mul_le_mul_of_nonneg_left ht.2 C.pos.le).trans_lt C.stop
lemma Blow {t : ℝ} (ht : t ∈ Ioc (0:ℝ) τ) : κ.A*w*t ≤ (C.B t)^2 := by
  rw [C.Bsq t ht]
  linarith only [sq_nonneg b₀,mul_pos (mul_pos (κ.Apos) ht.1) (sub_pos.mpr (C.wt ht))]

lemma primitive_der {t : ℝ} (ht : t ∈ Ioc (0:ℝ) τ) :
    HasDerivAt (fun s => primitive κ w b₀ s (C.B s)) (b₀^2/(C.B t)^3) t := by
  have ha := C.pos
  have hw := C.wpos
  have hA := κ.Apos
  have hb := C.Bpos _ ht
  have d : 0 < κ.a*b₀^2+κ.A*w^2 := by positivity
  have h : HasDerivAt (fun s : ℝ => w-κ.a*s) (-κ.a) t := by
    simpa using ((hasDerivAt_id' t).const_mul κ.a).const_sub w
  unfold primitive
  convert! (((((h.const_mul b₀).div (C.Bder t ht) hb.ne').const_sub w).const_mul b₀).div_const
    (κ.a*b₀^2+κ.A*w^2)) using 1
  field_simp
  linear_combination -κ.a*b₀^2 * (C.Bsq t ht)

def potential (Y : Walk g κ w S ε) (t : ℝ) : ℝ :=
  2*⟪(C.B t)⁻¹ • C.T t, Y.Y t-C.Z t⟫ + C.q t/C.B t*‖Y.Y t-C.Z t‖^2

def rateExpr (g T Z e e' : E) (B : ℝ) (κ : Param) (q : ℝ) : ℝ :=
  2*(⟪B⁻¹ • T,e'⟫ + ⟪(κ.A/B^3) • (g-κ.m • Z),e⟫) +
    (-κ.m*(κ.A/B^3) - q^2/B)*‖e‖^2 + q/B*(2*⟪e,e'⟫)

lemma pot_der (Y : Walk g κ w S ε) (hS : τ ≤ S) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) τ) :
    HasDerivWithinAt (C.potential Y)
      (rateExpr g (C.T t) (C.Z t) (Y.Y t-C.Z t) (Y.V t-C.T t) (C.B t) κ (C.q t))
      (Icc 0 S) t := by
  have he := (Y.der t ⟨ht.1.le,ht.2.trans hS⟩).sub (C.curve t ht).hasDerivWithinAt
  have he1 := (HasDerivWithinAt.inner ℝ (C.Tder t ht).hasDerivWithinAt he).const_mul 2
  have he2 := (C.qder t ht).hasDerivWithinAt.mul he.norm_sq
  unfold potential
  simpa only [rateExpr,add_assoc,Pi.add_def,Pi.sub_def,Pi.mul_def] using he1.add he2

omit C in
lemma diff_bound {t B q : ℝ} {T Z U V : E} (hB : 0 < B)
    (sq : B^2 = b₀^2 + κ.A * t * (2*w-κ.a*t))
    (s1 : ‖T‖ = c) (s2 : ‖V‖ ≤ 1)
    (edge : 2*⟪g,Z⟫-κ.m*‖Z‖^2 = c^2*(-2*w*t+κ.a*t^2))
    (obs : 2*⟪g,U⟫-κ.m*‖U‖^2 ≤ -2*w*t+κ.a*t^2+ε*t^2) :
    rateExpr g T Z (U-Z) (V-T) B κ q ≤ (1-c^2)* (b₀^2/B^3) + ε*(κ.A*t^2/B^3) := by
  have h1 : 2*⟪T,V-T⟫ ≤ 1-c^2-‖V-T‖^2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm T V,s1]
    nlinarith only [s2,norm_nonneg V]
  have h2 : 2*⟪g-κ.m • Z,U-Z⟫ ≤
      (1-c^2)*(-2*w*t+κ.a*t^2) + κ.m*‖U-Z‖^2 + ε*t^2 := by
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm U Z]
    linarith
  have h3 : 2*q*⟪U-Z,V-T⟫ ≤ ‖V-T‖^2+q^2*‖U-Z‖^2 := by
    have he := sq_nonneg ‖(V-T)-q • (U-Z)‖
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,real_inner_comm (U-Z) (V-T)] at he
    linarith
  unfold rateExpr
  rw [real_inner_smul_left,real_inner_smul_left]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg B),
     mul_le_mul_of_nonneg_left h2 (κ.Apos).le, mul_le_mul_of_nonneg_left h3 (sq_nonneg B),
     congrArg (fun x : ℝ => (1-c^2)*x) sq]

lemma growth {Y : Walk g κ w S ε} (hS : τ ≤ S) (he : 0 < ε) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) τ) :
    rateExpr g (C.T t) (C.Z t) (Y.Y t-C.Z t) (Y.V t-C.T t) (C.B t) κ (C.q t) ≤
      (1-c^2)*(b₀^2/(C.B t)^3) + ε*(1/(min κ.A κ.a*w)) := by
  have h : t ∈ Icc (0:ℝ) S := ⟨ht.1.le,ht.2.trans hS⟩
  exact (diff_bound (C.Bpos _ ht) (C.Bsq _ ht)
    (C.speed _ ht) (Y.speed t h) (C.edge _ ht) (Y.obs t h)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (quad_error C.pos ht.1 (C.wt ht) (C.Bpos _ ht) (C.Blow ht)) he.le) _)

lemma initial_bound {Y : Walk g κ w S ε} (hS : τ ≤ S) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) τ) :
    C.potential Y t ≤ (2*c*(1+c)+2*(1+c)^2)*(t/C.B t) := by
  have hn : ‖Y.Y t-C.Z t‖ ≤ (1+c)*t := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [Y.bound (show t ∈ Icc (0:ℝ) S from ⟨ht.1.le,ht.2.trans hS⟩),
      C.size t ⟨ht.1.le,ht.2⟩]
  have hT := (le_abs_self _).trans (abs_real_inner_le_norm (C.T t) (Y.Y t-C.Z t))
  rw [C.speed _ ht] at hT
  have pq : C.q t * ‖Y.Y t-C.Z t‖^2 ≤ 2*(1+c)^2*t := by
    apply le_of_mul_le_mul_right _ ht.1
    linarith only [mul_le_mul_of_nonneg_right (C.qbound _ ht) (sq_nonneg ‖Y.Y t-C.Z t‖),
      pow_le_pow_left₀ (norm_nonneg _) hn 2]
  unfold potential
  rw [real_inner_smul_left]
  have hB := C.Bpos t ht
  field_simp
  linarith only [pq,hT,mul_le_mul_of_nonneg_left hn C.scale.le]

lemma origin_prim : Tendsto (fun t => primitive κ w b₀ t (C.B t)) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : b₀ = 0
  · simp [primitive,h]
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : Tendsto (fun t : ℝ => Real.sqrt (b₀^2+κ.A*t*(2*w-κ.a*t)))
      (𝓝[>] 0) (𝓝 b₀) := by
    have hc : Continuous (fun t : ℝ => Real.sqrt (b₀^2+κ.A*t*(2*w-κ.a*t))) := by fun_prop
    simpa [Real.sqrt_sq C.base] using (hc.continuousAt (x:=0)).continuousWithinAt
      (s := Ioi 0) |>.tendsto
  have hb : Tendsto C.B (𝓝[>] 0) (𝓝 b₀) := by
    refine hr.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT C.time] with t ht
    rw [← C.Bsq t ht, Real.sqrt_sq (C.Bpos t ht).le]
  have hl : Tendsto (fun t : ℝ => b₀*(w-κ.a*t)/C.B t) (𝓝[>] 0) (𝓝 w) := by
    simpa [h,Pi.div_def] using ((tendsto_const_nhds (x:=b₀)).mul
      ((tendsto_const_nhds (x:=w)).sub (hid.const_mul κ.a))).div hb h
  unfold primitive
  simpa only [sub_self,mul_zero,zero_div] using
    ((((tendsto_const_nhds (x:=w)).sub hl).const_mul b₀).div_const
      (κ.a*b₀^2 + κ.A*w^2))

lemma origin_small : Tendsto (fun t => t/C.B t) (𝓝[>] 0) (𝓝 0) := by
  have hA := κ.Apos
  have hw := C.wpos
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htgt : Tendsto (fun t : ℝ => Real.sqrt (t/(κ.A*w))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.div_const (κ.A*w)).sqrt
  refine squeeze_zero' ?_ ?_ htgt
  · filter_upwards [Ioc_mem_nhdsGT C.time] with t ht
    exact div_nonneg ht.1.le (C.Bpos t ht).le
  · filter_upwards [Ioc_mem_nhdsGT C.time] with t ht
    have hp := C.Bpos _ ht
    have hu : (t/C.B t)^2 ≤ t/(κ.A*w) := by
      rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (C.Blow ht) ht.1.le]
    simpa only [Real.sqrt_sq (div_nonneg ht.1.le hp.le)] using Real.sqrt_le_sqrt hu

theorem comparison {Y : Walk g κ w S ε} (hS : τ ≤ S) (he : 0 < ε) :
    C.potential Y τ ≤ (1-c^2)*primitive κ w b₀ τ (C.B τ) + ε*(1/(min κ.A κ.a*w))*τ := by
  let J (t : ℝ) := (1-c^2)*primitive κ w b₀ t (C.B t) + ε*(1/(min κ.A κ.a*w))*t
  have derJ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) τ) :
      HasDerivAt J ((1-c^2)*(b₀^2/C.B t^3)+ε*(1/(min κ.A κ.a*w))) t := by
    unfold J
    simpa only [mul_one,Pi.add_def] using ((C.primitive_der ht).const_mul (1-c^2)).add
      ((hasDerivAt_id' t).const_mul (ε*(1/(min κ.A κ.a*w))))
  have limJ : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [J] using (C.origin_prim.const_mul (1-c^2)).add (hid.const_mul (ε*(1/(min κ.A κ.a*w))))
  let U (t : ℝ) := (2*c*(1+c)+2*(1+c)^2)*(t/C.B t)
  have lim : Tendsto (fun t => U t-J t) (𝓝[>] 0) (𝓝 0) := by
    simpa [U] using (C.origin_small.const_mul (2*c*(1+c)+2*(1+c)^2)).sub limJ
  apply sub_nonpos.mp
  apply ge_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT C.time] with t ht
  have hsub : Icc t τ ⊆ Icc (0:ℝ) S := Icc_subset_Icc ht.1.le hS
  have hm (r : ℝ) (hr : r ∈ Icc t τ) : r ∈ Ioc (0:ℝ) τ := ⟨ht.1.trans_le hr.1,hr.2⟩
  let G (r : ℝ) := C.potential Y r-J r
  let D (r : ℝ) := rateExpr g (C.T r) (C.Z r) (Y.Y r-C.Z r) (Y.V r-C.T r) (C.B r) κ (C.q r)
    - ((1-c^2)*(b₀^2/C.B r^3)+ε*(1/(min κ.A κ.a*w)))
  have dh (r : ℝ) (hr : r ∈ Icc t τ) : HasDerivWithinAt G (D r) (Icc t τ) r :=
    ((C.pot_der Y hS (hm _ hr)).mono hsub).sub (derJ _ (hm _ hr)).hasDerivWithinAt
  have hn : AntitoneOn G (Icc t τ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
    · exact fun r hr => (dh _ hr).continuousWithinAt
    · exact fun r hr => (dh r (interior_subset hr)).mono interior_subset
    · exact fun r hr => sub_nonpos.mpr (C.growth hS he (hm _ (interior_subset hr)))
  exact (hn (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2).trans
    (sub_le_sub (C.initial_bound (Y:=Y) hS ht) le_rfl)

/-- Multipliers at the end of a regular comparison arc.  The factor l is
BP+wW and the factor j is W/B in the analytic proof. -/
structure EndData (d : ℝ) where
  l : ℝ
  j : ℝ
  lp : 0 ≤ l
  jp : 0 ≤ j
  vector : C.Z τ + d • g = l • ((C.B τ)⁻¹ • C.T τ) +
    j • (g - κ.m • C.Z τ)
  slope : l*(C.q τ/C.B τ) = 1 + j*κ.m
  cancel : l*primitive κ w b₀ τ (C.B τ) + j*(-2*w*τ+κ.a*τ^2) = 0

variable {d : ℝ}
def EndData.err {C : Barrier g κ w τ c b₀} (E : C.EndData d) :=
  E.l*(1/(min κ.A κ.a*w))*τ + E.j*τ^2

theorem distance (E : C.EndData d) {Y : Walk g κ w S ε} (hS : τ ≤ S) (he : 0 < ε) :
    ‖Y.Y τ+d • g‖^2 ≤ ‖C.Z τ+d • g‖^2 + ε*E.err := by
  let e := Y.Y τ-C.Z τ
  have ht : τ ∈ Icc (0:ℝ) S := ⟨C.time.le,hS⟩
  have h1 := C.comparison (Y:=Y) hS he
  have h2 : 2*⟪g-κ.m • C.Z τ,e⟫ ≤ (1-c^2)*(-2*w*τ+κ.a*τ^2)+κ.m*‖e‖^2+ε*τ^2 := by
    unfold e
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (Y.Y τ) (C.Z τ)]
    linarith only [C.edge τ ⟨C.time,le_rfl⟩, Y.obs τ ht]
  have hd : ‖Y.Y τ+d • g‖^2 =
      ‖C.Z τ+d • g‖^2 + 2*⟪C.Z τ+d • g,e⟫ + ‖e‖^2 := by
    rw [← norm_add_sq_real,show C.Z τ+d • g+e = Y.Y τ+d • g by unfold e; abel]
  rw [hd]
  rw [add_assoc,add_le_add_iff_left,E.vector,inner_add_left,
      real_inner_smul_left,real_inner_smul_left (g-κ.m • C.Z τ) e E.j]
  change 2*⟪(C.B τ)⁻¹ • C.T τ,e⟫+C.q τ/C.B τ*‖e‖^2 ≤ _ at h1
  unfold EndData.err
  linarith only [mul_le_mul_of_nonneg_left h1 E.lp, mul_le_mul_of_nonneg_left h2 E.jp,
    congrArg (fun x => x*‖e‖^2) E.slope, congrArg (fun x => (1-c^2)*x) E.cancel]

omit C in
theorem extend_scalar {u v U δ k : ℝ} (hv : 0 ≤ v) (hU : 0 < U)
    (hδ : 0 ≤ δ) (hb : v ≤ u+δ) (hh : u^2 ≤ U^2+k) :
    v^2 ≤ (U+δ)^2 + (1+δ/U)*k := by
  refine (pow_le_pow_left₀ hv hb 2).trans ?_
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+δ/U by positivity)
  calc
    _ ≤ (U+δ)^2+(1+δ/U)*(u^2-U^2) := by
      field_simp
      linarith only [mul_nonneg hδ (sq_nonneg (u-U))]
    _ ≤ _ := by linarith only [h]

theorem extend (D : C.EndData d) {Y : Walk g κ w S ε} (hS : τ ≤ S) (he : 0 < ε)
    {U : ℝ} (hU : 0 < U) (hh : ‖C.Z τ+d • g‖^2 ≤ U^2) :
    ‖Y.Y S+d • g‖^2 ≤ (U+(S-τ))^2 + ε*((1+(S-τ)/U)*D.err) := by
  rw [show ε*((1+(S-τ)/U)*D.err) = (1+(S-τ)/U)*(ε*D.err) by ring]
  have ht : τ ∈ Icc (0:ℝ) S := ⟨C.time.le,hS⟩
  apply extend_scalar (u:=‖Y.Y τ+d • g‖) (norm_nonneg _) hU
    (sub_nonneg.mpr hS)
  · calc
      _ = ‖(Y.Y τ+d • g)+(Y.Y S-Y.Y τ)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add le_rfl (Y.dist ht (right_mem_Icc.mpr (C.time.le.trans hS)) hS))
  · exact (C.distance D hS he).trans (add_le_add hh le_rfl)

end Barrier

lemma drop_error {X Y k : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1/2 → X ≤ Y + ε*k) : X ≤ Y := by
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun ε : ℝ => Y+ε*k) (𝓝[>] 0) (𝓝 Y) := by
    simpa using (h0.mul_const k).const_add Y
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with ε he
  exact h ε he.1 he.2

/-- A single normalized step is certified by an arc and a possible straight extension. -/
theorem step_of_barrier [CompleteSpace E] {F : Smooth E} {w τ c b₀ d S U r : ℝ}
    {x : E} (C : Barrier (F.g x) κ w τ c b₀) (D : C.EndData d)
    (hd : 0 ≤ d) (hS : τ ≤ S) (hs : κ.a*S < w)
    (hU : 0 < U) (hh : ‖C.Z τ+d • F.g x‖^2 ≤ U^2)
    (hr : w-κ.a*S = r*w) (hfin : U+(S-τ) ≤ r*‖F.g x‖)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F (κ.a/(1+κ.a))) (hf : Strong F κ.lower) :
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x := by
  have ha := C.pos
  apply drop_error (k := (((1+(S-τ)/U)*D.err)+errBudget S d ‖F.g x‖)/2)
  intro ε he he'
  obtain ⟨Y,h⟩ := path_witness hf hd (C.time.trans_le hS) hs hval pl he he'
  have h1 := C.extend D (Y:=Y) hS he hU hh
  have hb := pow_le_pow_left₀ (add_nonneg hU.le (sub_nonneg.mpr hS)) hfin 2
  have hk : (w-κ.a*S)^2/κ.a + (r*‖F.g x‖)^2 = 2*(r^2*F.f x) := by
    rw [hr]
    field_simp
    linear_combination -(r^2) * hval
  linarith only [hb,hk,h1,h]

#print axioms step_of_barrier
end PL01.Family
