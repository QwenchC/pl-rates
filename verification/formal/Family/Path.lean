import PL01.Orbit
/-! Exact rates with additional curvature information. An admissible parameter κ
stores transformed PL and curvature constants. The limiting strongly convex
endpoint is handled separately. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family

structure Param where
  a : ℝ
  m : ℝ
  ha : 0 < a
  hm : m ≤ 1/2
  hA : 0 < a+m

namespace Param
variable (κ : Param)
def lower := -κ.m/(1-κ.m)
def p := κ.a/(1+κ.a)
def A := κ.a+κ.m
def b := κ.A/κ.a
def K := √κ.b
def n := 1-κ.m
lemma hn : 0 < 1-κ.m := by linarith only [κ.hm]
lemma npos : 0 < κ.n := κ.hn
lemma half : 1/2 ≤ κ.n := by unfold n; linarith only [κ.hm]
lemma lower_le : κ.lower < κ.p := by
  have := κ.ha
  rw [lower,p,div_lt_div_iff₀ κ.hn (by positivity)]
  linarith only [κ.hA]
lemma lower_ge : -1 ≤ κ.lower := by
  rw [lower,le_div_iff₀ κ.hn]
  linarith only [κ.hm]
lemma pl_pos : 0 < κ.p := (pl_ratio κ.ha).1
lemma pl_lt : κ.p < 1 := (pl_ratio κ.ha).2
lemma Apos : 0 < κ.A := κ.hA
lemma bpos : 0 < κ.b := div_pos κ.hA κ.ha
lemma Kpos : 0 < κ.K := sqrt_pos.mpr κ.bpos
lemma Ksq : κ.K^2 = κ.b := sq_sqrt κ.bpos.le
lemma Krel : κ.a*κ.K^2 = κ.A := by rw [Ksq,b,mul_div_cancel₀ _ κ.ha.ne']
lemma brel : κ.a*κ.b = κ.a+κ.m := by rw [b,mul_div_cancel₀ _ κ.ha.ne'];rfl
end Param

variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {F : Smooth E}

lemma inv_lower (hf : Strong F κ.lower) {r : ℝ} (J : Inverse F r) (u v : E) :
    J.f u + ⟪J.g u,v⟫ - (κ.m+κ.m^2*(1-r)/r)/2*‖v‖^2 ≤ J.f (u+v) := by
  have hr := J.pos
  have hn := κ.hn
  have hlo := hf (J.P u) (J.P u+(1-κ.m) • v)
  rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hn] at hlo
  change _+(1-κ.m)*⟪J.g u,v⟫+_ ≤ _ at hlo
  have h := J.upper (u+v) (J.P u+(1-κ.m) • v)
  have e : J.P u+(1-κ.m) • v-(u+v) = r • J.g u - κ.m • v := by
    rw [← J.center,sub_smul,one_smul];abel
  rw [e,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr] at h
  have alg : (1-κ.m)*⟪J.g u,v⟫+κ.lower/2*((1-κ.m)*‖v‖)^2 -
       ((r*‖J.g u‖)^2-2*(r*(κ.m*⟪J.g u,v⟫))+(|κ.m| * ‖v‖)^2)/(2*r) =
       -r/2*‖J.g u‖^2+⟪J.g u,v⟫-(κ.m+κ.m^2*(1-r)/r)/2*‖v‖^2 := by
    rw [mul_pow |κ.m|,sq_abs]
    unfold Param.lower
    field_simp
    ring
  change F.f (J.P u) - r/2*‖J.g u‖^2 + _ - _ ≤ _
  linarith only [hlo,h,alg]

structure Walk (g : E) (κ : Param) (w S ε : ℝ) where
  Y : ℝ → E
  V : ℝ → E
  init : Y 0 = 0
  der : ∀ t ∈ Icc (0:ℝ) S, HasDerivWithinAt Y (V t) (Icc 0 S) t
  speed : ∀ t ∈ Icc (0:ℝ) S, ‖V t‖ ≤ 1
  obs : ∀ t ∈ Icc (0:ℝ) S,
    2*⟪g,Y t⟫ - κ.m*‖Y t‖^2 ≤ -2*w*t + κ.a*t^2 + ε*t^2

namespace Walk
variable {w S ε : ℝ} {g : E} (Y : Walk g κ w S ε)

omit [CompleteSpace E] in
theorem dist {t r : ℝ} (hr : r ∈ Icc (0:ℝ) S) (ht : t ∈ Icc (0:ℝ) S)
    (hrt : r ≤ t) : ‖Y.Y t-Y.Y r‖ ≤ t-r := by
  have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    Y.der Y.speed hr ht
  simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrt)] using h

omit [CompleteSpace E] in
theorem bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) S) : ‖Y.Y t‖ ≤ t := by
  simpa [Y.init] using Y.dist (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
end Walk

theorem path_witness {w S d ε : ℝ} {x : E}
    (hf : Strong F κ.lower) (hd : 0 ≤ d) (hS : 0 < S) (hs : κ.a*S < w)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F (κ.a/(1+κ.a))) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ Y : Walk (F.g x) κ w S ε,
      2*F.f (x-(1+d) • F.g x) ≤ (w-κ.a*S)^2/κ.a + ‖Y.Y S + d • F.g x‖^2 +
      ε*errBudget S d ‖F.g x‖ := by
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
  refine ⟨⟨Y,V,h0,hder,hspeed,ho⟩,?_⟩
  let y := x-(1+d) • F.g x
  have hx := J.upper (u+Y S) y
  have eq : y-(u+Y S) = -(Y S+(d+η) • F.g x) := by
    unfold y u r
    module
  rw [eq,norm_neg] at hx
  have hc := hcost S (right_mem_Icc.mpr hS.le)
  rw [hu] at hc
  have hk := shifted_bound hd hη hη' (g:=F.g x) (hb S (right_mem_Icc.mpr hS.le))
  have hshift : 2*J.f (u+Y S) ≤ (w-κ.a*S)^2/κ.a + η*‖F.g x‖^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ha]
    unfold r at hc
    linarith only [hval,mul_le_mul_of_nonneg_right hc ha.le]
  have eq' : ‖Y S+(d+η) • F.g x‖^2/(2*r) = ‖Y S+(d+η) • F.g x‖^2/r/2 := by
    rw [mul_comm (2:ℝ) r, div_mul_eq_div_div]
  rw [eq'] at hx
  change 2*F.f y ≤ (w-κ.a*S)^2/κ.a + ‖Y S + d • F.g x‖^2 + _
  unfold r at hx
  have eb : 0 ≤ errBudget S d ‖F.g x‖ := by unfold errBudget;positivity
  linarith only [hx,hshift,hk,mul_le_mul_of_nonneg_right hsmall eb]

#print axioms path_witness
end PL01.Family
