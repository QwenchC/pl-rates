import Family.ELSearch
/-! A simultaneous quadratic upper bound and a quantitative terminal penalty.
The penalty is retained before throwing away the obstacle slack. -/
open Set Real Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E] {F : Smooth E} {x : E} {w S d ε η τ c b₀ : ℝ}

structure Cap (F : Smooth E) (x : E) (κ : Param) (w S ε η : ℝ) extends Walk (F.g x) κ w S ε where
  cone : ∀ u, (2*F.f u - (w-κ.a*S)^2/κ.a - η*‖F.g x‖^2)*(1-η) ≤
    ‖u-(x-F.g x+Y S+η • F.g x)‖^2

theorem full_path
    (hf : Strong F κ.lower) (hS : 0 < S) (hs : κ.a*S < w)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F (κ.a/(1+κ.a))) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ Nonempty (Cap F x κ w S ε η) := by
  have ha := κ.ha
  have hm : w^2 ≤ ‖F.g x‖^2 := by
    have h := pl x
    field_simp at h
    linarith
  let η := ε/(1+2*κ.m^2)
  have hη : 0 < η := by unfold η; positivity
  have hbnd : η*(1+2*κ.m^2)=ε := div_mul_cancel₀ _ (by positivity)
  have hsmall : η ≤ ε := by linarith only [hbnd,mul_nonneg hη.le (sq_nonneg κ.m)]
  have hη' := hsmall.trans_lt he'
  let r := 1-η
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨J⟩ := Inverse.exists_inv F hr hr'
  let u := x-r • F.g x
  have hu : J.f u = F.f x-r/2*‖F.g x‖^2 := J.val_at x
  have hv : J.g u = F.g x := by unfold Inverse.g u; rw [J.right]
  have level (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) (v : E)
      (hc : J.f u-w*t+κ.a/2*t^2 < J.f v) : w-κ.a*t < ‖J.g v‖ := by
    have pp : 2*(κ.a/(1+κ.a))*F.f (J.P v) ≤ ‖J.g v‖^2 := pl _
    have eqn : 2*κ.a*J.f v ≤ (1+κ.a*η)*‖J.g v‖^2 := by
      field_simp at pp
      unfold Inverse.f
      unfold r at *
      linarith only [pp]
    have ew : 2*κ.a*J.f u = w^2 + κ.a*η*‖F.g x‖^2 := by
      rw [hu]
      unfold r
      linarith only [hval]
    have hw : 0 < w-κ.a*t := by nlinarith [ht.2]
    by_contra! hn
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 := (pow_le_pow_left₀ hw.le (show w-κ.a*t ≤ w by nlinarith [ht.1]) 2).trans hm
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_pos ha hη).le
    linarith only [eqn,ew,h1,h3,mul_lt_mul_of_pos_left hc ha]
  obtain ⟨Y,V,h0,hD,hcost⟩ := clipped_descent u J.grad (by positivity) J.lip ha hS hs level
  have hder := fun t ht => (hD t ht).1
  have hspeed := fun t ht => (hD t ht).2
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : ‖Y t‖ ≤ t := by
    have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
       hder hspeed (left_mem_Icc.mpr hS.le) ht
    simpa [h0,Real.norm_eq_abs,abs_of_nonneg ht.1] using h
  have ho (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
      2*⟪F.g x,Y t⟫ - κ.m*‖Y t‖^2 ≤ -2*w*t+κ.a*t^2+ε*t^2 := by
    have h := (inv_lower hf J u (Y t)).trans (hcost t ht)
    rw [hv] at h
    have hc : κ.m^2*(1-r)/r ≤ ε := by
      have hfr : 1-r=η := by unfold r;ring
      rw [hfr]
      refine le_trans ?_ (show 2*κ.m^2*η ≤ ε by linarith only [hbnd,hη])
      rw [div_le_iff₀ hr]
      have ht' : 0 ≤ 2*r-1 := by unfold r; linarith
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg κ.m) hη.le) ht']
    linarith only [h,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Y t‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2) he.le]
  refine ⟨η,hη,hsmall,⟨⟨⟨Y,V,h0,hder,hspeed,ho⟩,?_⟩⟩⟩
  intro y
  have hx := J.upper (u+Y S) y
  have hc := hcost S (right_mem_Icc.mpr hS.le)
  rw [hu] at hc
  have hshift : 2*J.f (u+Y S) ≤ (w-κ.a*S)^2/κ.a + η*‖F.g x‖^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ha]
    unfold r at hc
    linarith only [hval,mul_le_mul_of_nonneg_right hc ha.le]
  have eq : x-F.g x+Y S+η • F.g x=u+Y S := by unfold u r;module
  change (2*F.f y - (w-κ.a*S)^2/κ.a - η*‖F.g x‖^2)*r ≤ ‖y-(x-F.g x+Y S+η • F.g x)‖^2
  rw [eq]
  field_simp at hx
  linarith only [hx,mul_le_mul_of_nonneg_right hshift hr.le]

def errorAt (F : Smooth E) (x : E) (y : E) (S : ℝ) :=
  3*‖F.g x‖^2+2*F.f y+(S+‖(x-F.g x)-y‖)^2+‖F.g y-F.g x‖^2

lemma Cap.improve (Y : Cap F x κ w S ε η) (ha : 0 < κ.a) (hS : 0 < S)
    (he : 0 < η) (he' : η < 1/2) :
    ∀ y : E, let Z := Y.Y S+((x-F.g x)-y)
    2*F.f y+‖F.g y+Z‖^2/2 ≤ (w-κ.a*S)^2/κ.a+‖Z‖^2+η*errorAt F x y S := by
  intro y Z
  let v := (1/2:ℝ) • (F.g y+Z)
  have hv := Y.cone (y+v)
  have hx : y+v-(x-F.g x+Y.Y S+η • F.g x) = v-Z-η • F.g x := by unfold Z;abel
  rw [hx,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos he,inner_sub_left,norm_sub_sq_real] at hv
  have hq := (abs_le.mp (F.quadratic y v)).1
  have hz : ‖Z‖ ≤ S+‖(x-F.g x)-y‖ := by
    refine (norm_add_le _ _).trans ?_
    exact add_le_add (Y.bound (right_mem_Icc.mpr hS.le)) le_rfl
  have hc := sq_nonneg ‖F.g y-F.g x-v‖
  rw [norm_sub_sq_real,inner_sub_left,real_inner_comm v (F.g x)] at hc
  have hj := sq_nonneg ‖Z-F.g x‖
  rw [norm_sub_sq_real] at hj
  have hi : 2*⟪F.g y,v⟫+2*⟪v,Z⟫-2*‖v‖^2 = ‖F.g y+Z‖^2/2 := by
    rw [real_inner_comm Z v,← mul_add,← inner_add_left]
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    ring
  change 2*F.f y+‖F.g y+Z‖^2/2 ≤ (w-κ.a*S)^2/κ.a+‖Z‖^2+
     η*(3*‖F.g x‖^2+2*F.f y+(S+‖(x-F.g x)-y‖)^2+‖F.g y-F.g x‖^2)
  linarith only [hv,hi,mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ 1-η),
    mul_nonneg he.le hc,mul_nonneg he.le hj,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) he.le,
    show 0 ≤ η*((w-κ.a*S)^2/κ.a) by positivity,mul_nonneg he.le (sq_nonneg ‖F.g x‖)]

def gap (κ : Param) (g : E) (w S : ℝ) (u : E) :=
  -2*w*S+κ.a*S^2-2*⟪g,u⟫+κ.m*‖u‖^2

namespace Barrier
omit [CompleteSpace E] in
theorem distance_penalty {g : E} (C : Barrier g κ w τ c b₀) (E : C.EndData d) {Y : Walk g κ w τ ε} (he : 0 < ε) :
    ‖Y.Y τ+d • g‖^2+E.j*gap κ g w τ (Y.Y τ) ≤ ‖C.Z τ+d • g‖^2 + ε*(E.l*(1/(min κ.A κ.a*w))*τ) := by
  have hS : τ ≤ τ := le_rfl
  let e := Y.Y τ-C.Z τ
  have h1 := C.comparison (Y:=Y) hS he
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
  change 2*⟪(C.B τ)⁻¹ • C.T τ,e⟫+C.q τ/C.B τ*‖e‖^2 ≤ _ at h1
  linarith only [mul_le_mul_of_nonneg_left h1 E.lp, mul_le_mul_of_nonneg_left h2 E.jp,
    congrArg (fun x => x*‖e‖^2) E.slope, congrArg (fun x => (1-c^2)*x) E.cancel]


end Barrier

def delta (F : Smooth E) (o : E) (W : ℝ) (z : E) := W+‖z-o‖^2-2*F.f z
def errorVec (F : Smooth E) (o z : E) := F.g z-(z-o)
def center (F : Smooth E) (x u : E) := x-F.g x+u

lemma Cap.at_point (Y : Cap F x κ w S ε η) (hS : 0 < S)
    (he : 0 < η) (he' : η ≤ ε) (hε : ε < 1/2) (z : E) :
    ‖errorVec F (center F x (Y.Y S)) z‖^2/2 ≤
      delta F (center F x (Y.Y S)) ((w-κ.a*S)^2/κ.a) z + ε*|errorAt F x z S| := by
  have h := Y.improve κ.ha hS he (he'.trans_lt hε) z
  have hu : z-center F x (Y.Y S) = -(Y.Y S+((x-F.g x)-z)) := by unfold center;abel
  rw [errorVec,delta,hu,sub_neg_eq_add,norm_neg]
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self (errorAt F x z S)) he.le).trans
    (mul_le_mul_of_nonneg_right he' (abs_nonneg _))
  linarith only [h,hh]

#print axioms full_path
#print axioms Barrier.distance_penalty
end PL01.Family
