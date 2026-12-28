import Family.PeakForce
/-! Shift the square in the comparison potential by a solution of the homogeneous equation. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

namespace Barrier
omit [CompleteSpace E] in
lemma translate_rate {t B q b : ℝ} {T Z U V : E} (W : E) (hB : 0 < B) (hb : 0 ≤ b) (hq : b ≤ q/B)
    (sq : B^2 = b₀^2 + κ.A * t * (2*w-κ.a*t))
    (s1 : ‖T‖ = c) (s2 : ‖V‖ ≤ 1)
    (edge : 2*⟪g,Z⟫-κ.m*‖Z‖^2 = c^2*(-2*w*t+κ.a*t^2))
    (obs : 2*⟪g,U⟫-κ.m*‖U‖^2 ≤ -2*w*t+κ.a*t^2+ε*t^2) :
    rateExpr g T Z (U-Z) (V-T) B κ q - b*(2*⟪U-Z-W,V-T-q • W⟫) ≤ (1-c^2)* (b₀^2/B^3) + ε*(κ.A*t^2/B^3) := by
  have h1 : 2*⟪T,V-T⟫ ≤ 1-c^2-‖V-T‖^2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm T V,s1]
    nlinarith only [s2,norm_nonneg V]
  have h2 : 2*⟪g-κ.m • Z,U-Z⟫ ≤
      (1-c^2)*(-2*w*t+κ.a*t^2) + κ.m*‖U-Z‖^2 + ε*t^2 := by
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm U Z]
    linarith
  have h3 : 2*q*⟪U-Z,V-T⟫-b*B*(2*⟪U-Z-W,V-T-q • W⟫) ≤
      ‖V-T‖^2+q^2*‖U-Z‖^2 := by
    let e := U-Z-W
    have h4 : 0 ≤ 2*b*B*q-(b*B)^2 := by
      rw [le_div_iff₀ hB] at hq
      nlinarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hb hB.le),sq_nonneg (b*B)]
    have h5 := sq_nonneg ‖(V-T-q • (U-Z))+(b*B) • e‖
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_comm (U-Z) (V-T)] at h5
    rw [show V-T-q • W = V-T-q • (U-Z)+q • e by unfold e;module,inner_add_right,
      real_inner_smul_right,show U-Z-W=e from rfl,real_inner_self_eq_norm_sq,
      real_inner_comm (V-T-q • (U-Z)) e]
    linarith only [h5,mul_nonneg h4 (sq_nonneg ‖e‖)]
  unfold rateExpr
  rw [real_inner_smul_left,real_inner_smul_left]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg B),
     mul_le_mul_of_nonneg_left h2 (κ.Apos).le, mul_le_mul_of_nonneg_left h3 (sq_nonneg B),
     congrArg (fun x : ℝ => (1-c^2)*x) sq]

variable (C : Barrier g κ w τ c b₀)
include C
omit [CompleteSpace E] in
lemma translated {s b : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) (hb : 0 ≤ b)
    (hq : ∀ t ∈ Icc s τ, b ≤ C.q t / C.B t)
    (Y : Walk g κ w τ ε) (he : 0 < ε)
    {W : ℝ → E} (hw : ∀ t ∈ Ioc (0:ℝ) τ, HasDerivAt W (C.q t • W t) t) :
    C.potential Y τ + b*‖Y.Y s-C.Z s-W s‖^2 ≤
      (1-c^2)*primitive κ w b₀ τ (C.B τ) + ε*(1/(min κ.A κ.a*w))*τ + b*‖Y.Y τ-C.Z τ-W τ‖^2 := by
  let J (t : ℝ) := (1-c^2)*primitive κ w b₀ t (C.B t) + ε*(1/(min κ.A κ.a*w))*t
  have derJ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) τ) :
      HasDerivAt J ((1-c^2)*(b₀^2/C.B t^3)+ε*(1/(min κ.A κ.a*w))) t := by
    unfold J
    simpa only [mul_one,Pi.add_def] using ((C.primitive_der ht).const_mul (1-c^2)).add
      ((hasDerivAt_id' t).const_mul (ε*(1/(min κ.A κ.a*w))))
  have hsub : Icc s τ ⊆ Icc (0:ℝ) τ := Icc_subset_Icc hs.1.le le_rfl
  have hm (t : ℝ) (ht : t ∈ Icc s τ) : t ∈ Ioc (0:ℝ) τ := ⟨hs.1.trans_le ht.1,ht.2⟩
  let G (r : ℝ) := C.potential Y r-b*‖Y.Y r-C.Z r-W r‖^2-J r
  let D (r : ℝ) := rateExpr g (C.T r) (C.Z r) (Y.Y r-C.Z r) (Y.V r-C.T r) (C.B r) κ (C.q r)
    - b*(2*⟪Y.Y r-C.Z r-W r,Y.V r-C.T r-C.q r • W r⟫) - ((1-c^2)*(b₀^2/C.B r^3)+ε*(1/(min κ.A κ.a*w)))
  have dh (r : ℝ) (hr : r ∈ Icc s τ) : HasDerivWithinAt G (D r) (Icc s τ) r := by
    have hey := ((Y.der r (hsub hr)).sub (C.curve _ (hm _ hr)).hasDerivWithinAt).sub
      (hw r (hm _ hr)).hasDerivWithinAt
    exact (((C.pot_der Y le_rfl (hm _ hr)).sub (hey.norm_sq.const_mul b)).mono hsub).sub
      (derJ _ (hm _ hr)).hasDerivWithinAt
  have hn : AntitoneOn G (Icc s τ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
    · exact fun r hr => (dh _ hr).continuousWithinAt
    · exact fun r hr => (dh r (interior_subset hr)).mono interior_subset
    intro r hr
    have hh := interior_subset hr
    have h := hm _ hh
    exact sub_nonpos.mpr ((translate_rate (W r) (C.Bpos _ h) hb (hq _ hh) (C.Bsq _ h)
      (C.speed _ h) (Y.speed r (hsub hh)) (C.edge _ h) (Y.obs r (hsub hh))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (quad_error C.pos h.1 (C.wt h) (C.Bpos _ h) (C.Blow h)) he.le) _))
  have h1 := hn (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  have h2 : C.potential Y s ≤ J s := (C.prefixAt hs).comparison hs.2 he
  change C.potential Y τ + b*‖Y.Y s-C.Z s-W s‖^2 ≤ J τ+b*‖Y.Y τ-C.Z τ-W τ‖^2
  unfold G at h1
  linarith only [h1,h2]

omit [CompleteSpace E] in
lemma translated_distance (D : C.EndData d) {s b : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) (hb : 0 ≤ b)
    (hq : ∀ t ∈ Icc s τ, b ≤ C.q t / C.B t) (Y : Walk g κ w τ ε) (he : 0 < ε)
    {W : ℝ → E} (hw : ∀ t ∈ Ioc (0:ℝ) τ, HasDerivAt W (C.q t • W t) t) :
    ‖Y.Y τ+d • g‖^2+D.j*gap κ g w τ (Y.Y τ)+D.l*b*‖Y.Y s-C.Z s-W s‖^2 ≤
      ‖C.Z τ+d • g‖^2 + ε*(D.l*(1/(min κ.A κ.a*w))*τ)+ D.l*b*‖Y.Y τ-C.Z τ-W τ‖^2 := by
  let e := Y.Y τ-C.Z τ
  have h1 := C.translated hs hb hq Y he hw
  have h2 : 2*⟪g-κ.m • C.Z τ,e⟫ + gap κ g w τ (Y.Y τ) ≤ (1-c^2)*(-2*w*τ+κ.a*τ^2)+κ.m*‖e‖^2 := by
    unfold e gap
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (Y.Y τ) (C.Z τ)]
    linarith only [C.edge τ ⟨C.time,le_rfl⟩]
  have hd : ‖Y.Y τ+d • g‖^2 =
      ‖C.Z τ+d • g‖^2 + 2*⟪C.Z τ+d • g,e⟫ + ‖e‖^2 := by
    rw [← norm_add_sq_real,show C.Z τ+d • g+e = Y.Y τ+d • g by unfold e; abel]
  rw [hd]
  rw [D.vector,inner_add_left,
      real_inner_smul_left,real_inner_smul_left (g-κ.m • C.Z τ) e D.j]
  change 2*⟪(C.B τ)⁻¹ • C.T τ,e⟫+C.q τ/C.B τ*‖e‖^2 + _ ≤ _ at h1
  linarith only [mul_le_mul_of_nonneg_left h1 D.lp, mul_le_mul_of_nonneg_left h2 D.jp,
    congrArg (fun x => x*‖e‖^2) D.slope, congrArg (fun x => (1-c^2)*x) D.cancel]




end Barrier
#print axioms Barrier.translated_distance
end PL01.Family
