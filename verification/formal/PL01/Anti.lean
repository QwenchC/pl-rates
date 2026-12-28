import PL01.Descent
/-! An inverse to I - ρ∇f at 0 < ρ < 1, its envelope, and the path constraints. -/
open Set Filter Asymptotics
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem grad_of_lower {f : E → ℝ} {g : E → E} {c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 < L)
    (lip : ∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖)
    (lower : ∀ x h, f x + ⟪g x,h⟫ - c*‖h‖^2 ≤ f (x+h)) (x : E) :
    HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε/(L+c), by positivity, ?_⟩
  intro h hd
  rw [dist_zero_right,lt_div_iff₀ (by positivity : 0 < L+c)] at hd
  have hsmall := mul_le_mul_of_nonneg_right hd.le (norm_nonneg h)
  have up := lower (x+h) (-h)
  rw [add_neg_cancel_right,inner_neg_right,norm_neg] at up
  have l := lip (x+h) x
  rw [add_sub_cancel_left] at l
  have hh := (abs_real_inner_le_norm (g (x+h)-g x) h).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg h))
  rw [inner_sub_left] at hh
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [hsmall,lower x h,mul_nonneg hL.le (sq_nonneg ‖h‖)]
  · linarith only [hsmall,up,(abs_le.mp hh).2]

structure Inverse (F : Smooth E) (r : ℝ) where
  pos : 0 < r
  lt : r < 1
  P : E → E
  eqn : ∀ u, P u = u + r • F.g (P u)

namespace Inverse

variable {F : Smooth E} {r : ℝ}
theorem exists_inv (F : Smooth E) (hr : 0 < r) (hr' : r < 1) : Nonempty (Inverse F r) := by
  let k : ℝ≥0 := ⟨r,hr.le⟩
  let T (u v : E) := u + r • F.g v
  have h (u : E) : ContractingWith k (T u) := by
    refine ⟨by exact_mod_cast hr',LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    unfold T
    rw [dist_add_left,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (F.lip x y) hr.le
  exact ⟨hr,hr',fun u => ContractingWith.fixedPoint (T u) (h u),
    fun u => (h u).fixedPoint_isFixedPt.symm⟩

variable (I : Inverse F r)

def g (u : E) := F.g (I.P u)
def f (u : E) := F.f (I.P u) - r/2*‖I.g u‖^2

lemma center (u : E) : I.P u - u = r • I.g u := by
  exact sub_eq_iff_eq_add'.mpr (I.eqn u)

theorem lip (u v : E) : ‖I.g u-I.g v‖ ≤ (1/(1-r))*‖u-v‖ := by
  have e : I.P u-I.P v = (u-v)+r • (I.g u-I.g v) := by
    rw [smul_sub,← I.center,← I.center]
    abel
  have h : ‖I.g u-I.g v‖ ≤ ‖I.P u-I.P v‖ := F.lip _ _
  rw [e] at h
  have hl := h.trans (norm_add_le _ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos I.pos] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr I.lt)]
  linarith

theorem right (x : E) : I.P (x-r • F.g x) = x := by
  let u := x-r • F.g x
  have h : I.P u - x = r • (I.g u-F.g x) := by
    rw [smul_sub,← I.center]
    unfold u
    abel
  have h' : ‖I.P u-x‖ ≤ r*‖I.P u-x‖ := by
    calc
      _ = ‖r • (I.g u-F.g x)‖ := congrArg norm h
      _ = r*‖I.g u-F.g x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos I.pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left (F.lip _ _) I.pos.le
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith only [h',mul_nonneg (sub_nonneg.mpr I.lt.le) (norm_nonneg (I.P u-x)),
      I.lt,norm_nonneg (I.P u-x)] : ‖I.P u-x‖ = 0))

theorem val_at (x : E) : I.f (x-r • F.g x) = F.f x - r/2*‖F.g x‖^2 := by
  simp only [f,g,I.right]

theorem upper (u x : E) : F.f x ≤ I.f u + ‖x-u‖^2/(2*r) := by
  let v := x-I.P u
  have h := (abs_le.mp (F.quadratic (I.P u) v)).2
  rw [show I.P u+v=x by unfold v; abel] at h
  have h' : x-u = v+r • I.g u := by rw [← I.center]; unfold v; abel
  change F.f x - F.f (I.P u)-⟪I.g u,v⟫ ≤ _ at h
  rw [h',norm_add_sq_real,real_inner_smul_right,real_inner_comm (I.g u) v,
    norm_smul,Real.norm_eq_abs,abs_of_pos I.pos]
  unfold f
  have hr := I.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h I.pos.le,
    mul_nonneg (sub_nonneg.mpr I.lt.le) (sq_nonneg ‖v‖)]

theorem lower (u v : E) : I.f u + ⟪I.g u,v⟫ - 1/(2*(1+r))*‖v‖^2 ≤ I.f (u+v) := by
  have hr := I.pos
  let s := 1/(1+r)
  have hs : 0 < s := by unfold s; positivity
  have h := (abs_le.mp (F.quadratic (I.P u) (s • v))).1
  change -_ ≤ _ - _ - ⟪I.g u,s • v⟫ at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,real_inner_smul_right] at h
  have h' := I.upper (u+v) (I.P u+s • v)
  have e : I.P u+s • v-(u+v) = r • I.g u- (r*s) • v := by
    rw [← I.center,show r*s = 1-s by unfold s; field_simp; ring,sub_smul,one_smul]
    abel
  rw [e,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos (mul_pos hr hs)] at h'
  change F.f (I.P u) - r/2*‖I.g u‖^2 + _ - _ ≤ _
  have algebra :
      -((s*‖v‖)^2/2)+s*⟪I.g u,v⟫ -
        ((r*‖I.g u‖)^2-2*(r*(r*s*⟪I.g u,v⟫))+(r*s*‖v‖)^2)/(2*r) =
      -r/2*‖I.g u‖^2 + ⟪I.g u,v⟫ - 1/(2*(1+r))*‖v‖^2 := by
    unfold s
    field_simp
    ring
  linarith only [algebra,h,h']

theorem grad (u : E) : HasGradientAt I.f (I.g u) u := by
  have hr := I.pos
  have hl := I.lt
  exact grad_of_lower (by positivity) (by positivity) I.lip I.lower u

end Inverse

/-- Formulation with a uniform quadratic error in the path obstacle. -/
structure Walk (g : E) (a w S ε : ℝ) where
  Y : ℝ → E
  V : ℝ → E
  init : Y 0 = 0
  der : ∀ t ∈ Icc (0:ℝ) S, HasDerivWithinAt Y (V t) (Icc 0 S) t
  speed : ∀ t ∈ Icc (0:ℝ) S, ‖V t‖ ≤ 1
  obs : ∀ t ∈ Icc (0:ℝ) S,
    2*⟪g,Y t⟫ - (1/2:ℝ)*‖Y t‖^2 ≤ -2*w*t + a*t^2 + ε*t^2

namespace Walk
variable {a w S ε : ℝ} {g : E} (Y : Walk g a w S ε)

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

def errBudget (S d M : ℝ) := 4*(S+d*M)^2 + 5*M^2

omit [CompleteSpace E] in
lemma shifted_bound {d ε : ℝ} (hd : 0 ≤ d)
    (he : 0 < ε) (he' : ε < 1/2) {v g : E} {S : ℝ} (hv : ‖v‖ ≤ S) :
    ε*‖g‖^2 + ‖v + (d+ε) • g‖^2 / (1-ε) ≤
      ‖v + d • g‖^2 + ε * errBudget S d ‖g‖ := by
  let y := v + d • g
  have hy : ‖y‖ ≤ S+d*‖g‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    exact add_le_add_left hv _
  have hh := sq_nonneg ‖y-g‖
  rw [norm_sub_sq_real] at hh
  have hr : 0 < 1-ε := by linarith
  have hk : ‖v+(d+ε) • g‖^2 ≤ ‖y‖^2 + ε*(‖y‖^2+2*‖g‖^2) := by
    rw [show v+(d+ε) • g = y + ε • g by unfold y; module,
      norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    linarith only [mul_nonneg he.le hh,mul_nonneg
      (mul_nonneg he.le (show 0 ≤ 1-ε by linarith)) (sq_nonneg ‖g‖)]
  have hb : ‖v+(d+ε) • g‖^2/(1-ε) ≤ ‖y‖^2 + 4*ε*(‖y‖^2+‖g‖^2) := by
    rw [div_le_iff₀ hr]
    linarith only [hk,mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr he'.le))
      (add_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖g‖))]
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) he.le
  change _ ≤ ‖y‖^2 + _
  unfold errBudget
  linarith only [hb,hl]

theorem path_witness {F : Smooth E} {a w S d ε : ℝ} {x : E}
    (ha : 0 < a) (hd : 0 ≤ d) (hS : 0 < S) (hs : a*S < w)
    (hval : 2*a*F.f x = w^2+a*‖F.g x‖^2)
    (pl : PL F (a/(1+a))) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ Y : Walk (F.g x) a w S ε,
      2*F.f (x-(1+d) • F.g x) ≤ (w-a*S)^2/a + ‖Y.Y S + d • F.g x‖^2 +
      ε*errBudget S d ‖F.g x‖ := by
  have hm : w^2 ≤ ‖F.g x‖^2 := by
    have h := pl x
    field_simp at h
    linarith
  let r := 1-ε
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨J⟩ := Inverse.exists_inv F hr hr'
  let u := x-r • F.g x
  have hu : J.f u = F.f x-r/2*‖F.g x‖^2 := J.val_at x
  have hv : J.g u = F.g x := by unfold Inverse.g u; rw [J.right]
  have level (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) (v : E)
      (hc : J.f u-w*t+a/2*t^2 < J.f v) : w-a*t < ‖J.g v‖ := by
    have pp : 2*(a/(1+a))*F.f (J.P v) ≤ ‖J.g v‖^2 := pl _
    have eqn : 2*a*J.f v ≤ (1+a*ε)*‖J.g v‖^2 := by
      field_simp at pp
      unfold Inverse.f
      unfold r at *
      linarith only [pp]
    have ew : 2*a*J.f u = w^2 + a*ε*‖F.g x‖^2 := by
      rw [hu]
      unfold r
      linarith only [hval]
    have hw : 0 < w-a*t := by nlinarith [ht.2]
    by_contra! hn
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 := (pow_le_pow_left₀ hw.le (show w-a*t ≤ w by nlinarith [ht.1]) 2).trans hm
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_pos ha he).le
    linarith only [eqn,ew,h1,h3,mul_lt_mul_of_pos_left hc ha]
  obtain ⟨Y,V,h0,hD,hcost⟩ := clipped_descent u J.grad (by positivity) J.lip ha hS hs level
  have hder := fun t ht => (hD t ht).1
  have hspeed := fun t ht => (hD t ht).2
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : ‖Y t‖ ≤ t := by
    have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
       hder hspeed (left_mem_Icc.mpr hS.le) ht
    simpa [h0,Real.norm_eq_abs,abs_of_nonneg ht.1] using h
  have ho (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
      2*⟪F.g x,Y t⟫ - (1/2:ℝ)*‖Y t‖^2 ≤ -2*w*t+a*t^2+ε*t^2 := by
    have h := (J.lower u (Y t)).trans (hcost t ht)
    rw [hv] at h
    have hc : 1/(2*(1+r)) ≤ 1/4+ε/2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold r
      nlinarith
    linarith only [h,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Y t‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2) he.le]
  refine ⟨⟨Y,V,h0,hder,hspeed,ho⟩,?_⟩
  let y := x-(1+d) • F.g x
  have hx := J.upper (u+Y S) y
  have eq : y-(u+Y S) = -(Y S+(d+ε) • F.g x) := by
    unfold y u r
    module
  rw [eq,norm_neg] at hx
  have hc := hcost S (right_mem_Icc.mpr hS.le)
  rw [hu] at hc
  have hk := shifted_bound hd he he' (g:=F.g x) (hb S (right_mem_Icc.mpr hS.le))
  have hshift : 2*J.f (u+Y S) ≤ (w-a*S)^2/a + ε*‖F.g x‖^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ha]
    unfold r at hc
    linarith only [hval,mul_le_mul_of_nonneg_right hc ha.le]
  have eq' : ‖Y S+(d+ε) • F.g x‖^2/(2*r) = ‖Y S+(d+ε) • F.g x‖^2/r/2 := by
    rw [mul_comm (2:ℝ) r, div_mul_eq_div_div]
  rw [eq'] at hx
  change 2*F.f y ≤ (w-a*S)^2/a + ‖Y S + d • F.g x‖^2 + _
  unfold r at hx
  linarith only [hx,hshift,hk]

#print axioms path_witness
end PL01
