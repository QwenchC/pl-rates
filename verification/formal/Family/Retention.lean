import Family.Pencil
/-! Control of interior displacements by the terminal deficit. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r ℓ : ℝ}

namespace Barrier

lemma rate_shift {t B q b : ℝ} {T Z U V : E} (hB : 0 < B) (hb : 0 ≤ b) (hq : b ≤ q/B)
    (sq : B^2 = b₀^2 + κ.A * t * (2*w-κ.a*t))
    (s1 : ‖T‖ = c) (s2 : ‖V‖ ≤ 1)
    (edge : 2*⟪g,Z⟫-κ.m*‖Z‖^2 = c^2*(-2*w*t+κ.a*t^2))
    (obs : 2*⟪g,U⟫-κ.m*‖U‖^2 ≤ -2*w*t+κ.a*t^2+ε*t^2) :
    rateExpr g T Z (U-Z) (V-T) B κ q - b*(2*⟪U-Z,V-T⟫) ≤
      (1-c^2)*(b₀^2/B^3) + ε*(κ.A*t^2/B^3) := by
  refine le_trans ?_ (diff_bound (q:=q-b*B) hB sq s1 s2 edge obs)
  rw [le_div_iff₀ hB] at hq
  have hp : 0 ≤ 2*q-b*B := by linarith only [hq,mul_nonneg hb hB.le]
  unfold rateExpr
  rw [add_sub_assoc]
  have h : q/B*(2*⟪U-Z,V-T⟫)-b*(2*⟪U-Z,V-T⟫) =
      (q-b*B)/B*(2*⟪U-Z,V-T⟫) := by field_simp
  rw [h]
  gcongr
  all_goals nlinarith only [mul_nonneg hb hB.le,mul_nonneg (mul_nonneg hb hB.le) hp,hq]

variable (C : Barrier g κ w τ c b₀)
include C

def prefixAt {s : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) : Barrier g κ w s c b₀ where
  pos := C.pos
  time := hs.1
  stop := C.wt hs
  scale := C.scale
  base := C.base
  Z := C.Z
  T := C.T
  B := C.B
  q := C.q
  size _ ht := C.size _ ⟨ht.1,ht.2.trans hs.2⟩
  speed _ ht := C.speed _ ⟨ht.1,ht.2.trans hs.2⟩
  curve _ ht := C.curve _ ⟨ht.1,ht.2.trans hs.2⟩
  edge _ ht := C.edge _ ⟨ht.1,ht.2.trans hs.2⟩
  Bpos _ ht := C.Bpos _ ⟨ht.1,ht.2.trans hs.2⟩
  Bsq _ ht := C.Bsq _ ⟨ht.1,ht.2.trans hs.2⟩
  Bder _ ht := C.Bder _ ⟨ht.1,ht.2.trans hs.2⟩
  Tder _ ht := C.Tder _ ⟨ht.1,ht.2.trans hs.2⟩
  qbound _ ht := C.qbound _ ⟨ht.1,ht.2.trans hs.2⟩
  qder _ ht := C.qder _ ⟨ht.1,ht.2.trans hs.2⟩

lemma margin (hq : ∀ t ∈ Ioc (0:ℝ) τ, 0 < C.q t)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) :
    ∃ b > 0, ∀ t ∈ Icc s τ, b ≤ C.q t / C.B t := by
  have hm (t : ℝ) (ht : t ∈ Icc s τ) : t ∈ Ioc (0:ℝ) τ := ⟨hs.1.trans_le ht.1,ht.2⟩
  have hc : ContinuousOn (fun t => C.q t/C.B t) (Icc s τ) :=
    fun t ht => (C.qder _ (hm t ht)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hh⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.2) hc
  exact ⟨_,div_pos (hq _ (hm t ht)) (C.Bpos _ (hm t ht)),fun _ hu => hh hu⟩

lemma retained {s b : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) (hb : 0 ≤ b)
    (hq : ∀ t ∈ Icc s τ, b ≤ C.q t / C.B t)
    (Y : Walk g κ w τ ε) (he : 0 < ε) :
    C.potential Y τ + b*‖Y.Y s-C.Z s‖^2 ≤
      (1-c^2)*primitive κ w b₀ τ (C.B τ) + ε*(1/(min κ.A κ.a*w))*τ + b*‖Y.Y τ-C.Z τ‖^2 := by
  let J (t : ℝ) := (1-c^2)*primitive κ w b₀ t (C.B t) + ε*(1/(min κ.A κ.a*w))*t
  have derJ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) τ) :
      HasDerivAt J ((1-c^2)*(b₀^2/C.B t^3)+ε*(1/(min κ.A κ.a*w))) t := by
    unfold J
    simpa only [mul_one,Pi.add_def] using ((C.primitive_der ht).const_mul (1-c^2)).add
      ((hasDerivAt_id' t).const_mul (ε*(1/(min κ.A κ.a*w))))
  have hsub : Icc s τ ⊆ Icc (0:ℝ) τ := Icc_subset_Icc hs.1.le le_rfl
  have hm (t : ℝ) (ht : t ∈ Icc s τ) : t ∈ Ioc (0:ℝ) τ := ⟨hs.1.trans_le ht.1,ht.2⟩
  let G (r : ℝ) := C.potential Y r-b*‖Y.Y r-C.Z r‖^2-J r
  let D (r : ℝ) := rateExpr g (C.T r) (C.Z r) (Y.Y r-C.Z r) (Y.V r-C.T r) (C.B r) κ (C.q r)
    - b*(2*⟪Y.Y r-C.Z r,Y.V r-C.T r⟫) - ((1-c^2)*(b₀^2/C.B r^3)+ε*(1/(min κ.A κ.a*w)))
  have dh (r : ℝ) (hr : r ∈ Icc s τ) : HasDerivWithinAt G (D r) (Icc s τ) r := by
    have hey := (Y.der r (hsub hr)).sub (C.curve _ (hm _ hr)).hasDerivWithinAt
    exact (((C.pot_der Y le_rfl (hm _ hr)).sub (hey.norm_sq.const_mul b)).mono hsub).sub
      (derJ _ (hm _ hr)).hasDerivWithinAt
  have hn : AntitoneOn G (Icc s τ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
    · exact fun r hr => (dh _ hr).continuousWithinAt
    · exact fun r hr => (dh r (interior_subset hr)).mono interior_subset
    intro r hr
    have hh := interior_subset hr
    have h := hm _ hh
    exact sub_nonpos.mpr ((rate_shift (C.Bpos _ h) hb (hq _ hh) (C.Bsq _ h)
      (C.speed _ h) (Y.speed r (hsub hh)) (C.edge _ h) (Y.obs r (hsub hh))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (quad_error C.pos h.1 (C.wt h) (C.Bpos _ h) (C.Blow h)) he.le) _))
  have h1 := hn (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  have h2 : C.potential Y s ≤ J s := (C.prefixAt hs).comparison hs.2 he
  change C.potential Y τ + b*‖Y.Y s-C.Z s‖^2 ≤ J τ+b*‖Y.Y τ-C.Z τ‖^2
  unfold G at h1
  linarith only [h1,h2]

lemma retained_distance (E : C.EndData d) {s b : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) (hb : 0 ≤ b)
    (hq : ∀ t ∈ Icc s τ, b ≤ C.q t / C.B t) (Y : Walk g κ w τ ε) (he : 0 < ε) :
    ‖Y.Y τ+d • g‖^2+E.j*gap κ g w τ (Y.Y τ)+E.l*b*‖Y.Y s-C.Z s‖^2 ≤
      ‖C.Z τ+d • g‖^2 + ε*(E.l*(1/(min κ.A κ.a*w))*τ)+ E.l*b*‖Y.Y τ-C.Z τ‖^2 := by
  let e := Y.Y τ-C.Z τ
  have h1 := C.retained hs hb hq Y he
  have h2 : 2*⟪g-κ.m • C.Z τ,e⟫ + gap κ g w τ (Y.Y τ) ≤ (1-c^2)*(-2*w*τ+κ.a*τ^2)+κ.m*‖e‖^2 := by
    unfold e gap
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (Y.Y τ) (C.Z τ)]
    linarith only [C.edge τ ⟨C.time,le_rfl⟩]
  have hd : ‖Y.Y τ+d • g‖^2 =
      ‖C.Z τ+d • g‖^2 + 2*⟪C.Z τ+d • g,e⟫ + ‖e‖^2 := by
    rw [← norm_add_sq_real,show C.Z τ+d • g+e = Y.Y τ+d • g by unfold e; abel]
  rw [hd]
  rw [E.vector,inner_add_left,
      real_inner_smul_left,real_inner_smul_left (g-κ.m • C.Z τ) e E.j]
  change 2*⟪(C.B τ)⁻¹ • C.T τ,e⟫+C.q τ/C.B τ*‖e‖^2 + _ ≤ _ at h1
  linarith only [mul_le_mul_of_nonneg_left h1 E.lp, mul_le_mul_of_nonneg_left h2 E.jp,
    congrArg (fun x => x*‖e‖^2) E.slope, congrArg (fun x => (1-c^2)*x) E.cancel]



end Barrier

#print axioms Barrier.retained_distance
end PL01.Family
