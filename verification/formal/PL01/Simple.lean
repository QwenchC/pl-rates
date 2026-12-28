import PL01.Optimal
/-! A closed-form upper bound. A second observation at the midpoint gives
strictness whenever the nonquadratic formula applies. -/
open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a w S d ε θ p h : ℝ} {g : E}

lemma Walk.two_samples (Y : Walk g a w S ε)
    (hS : 0 < S) (hd : 0 < d) (he : 0 < ε) (ht : 0 < θ) (ht' : θ ≤ 1) :
    ‖Y.Y S+d • g‖^2 ≤ S^2 + d*(-2*w*S+A a*S^2+ε*S^2) + d^2*‖g‖^2 -
      d*θ*A a*S^2/2+(d*θ)^2*‖g‖^2 := by
  have hs := right_mem_Icc.mpr hS.le
  have hq : S/2 ∈ Icc (0:ℝ) S := ⟨by linarith,by linarith⟩
  have hb := pow_le_pow_left₀ (norm_nonneg _) (Y.bound hs) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (Y.bound hq) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (Y.dist hq hs hq.2) 2
  have H : 2*⟪g,Y.Y S⟫ ≤ -2*w*S+A a*S^2+ε*S^2 := by
    unfold A
    linarith only [Y.obs S hs,hb]
  have M : 4*⟪g,Y.Y (S/2)⟫ ≤ -2*w*S+A a*S^2/2+ε*S^2 := by
    unfold A
    linarith only [Y.obs (S/2) hq,h1,mul_nonneg he.le (sq_nonneg S)]
  have P : ‖Y.Y S‖^2+‖Y.Y S-(2:ℝ) • Y.Y (S/2)‖^2 ≤ S^2 := by
    rw [norm_sub_sq_real] at h2
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith only [h1,h2]
  have Hsq := sq_nonneg ‖Y.Y S-(2:ℝ) • Y.Y (S/2)-(d*θ) • g‖
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm g,inner_sub_right,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at Hsq
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm g,
    norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  linarith only [P,Hsq,mul_le_mul_of_nonneg_left H (mul_nonneg hd.le (sub_nonneg.mpr ht')),
    mul_le_mul_of_nonneg_left M (mul_pos hd ht).le]

variable [CompleteSpace E] {F : Smooth E} {x : E}

lemma simple_strict (ha : 0 < a) (hd : 0 < d)
    (pl : PL F (a/(1+a))) (hw : 0 < w)
    (hv : 2*a*F.f x = w^2+a*‖F.g x‖^2) :
    2*a*F.f (x-(1+d) • F.g x) < d^2*(2*a*F.f x) +
      (1-A a*d*(1+d))*(1+d)*w^2/(a+1+d*A a) := by
  have hA := apos ha
  let S := (1+d)*w/(a+1+d*A a)
  have hS : 0 < S := by unfold S; positivity
  have heq : (a+1+d*A a)*S = (1+d)*w := mul_div_cancel₀ _ (by positivity)
  have hs : a*S < w := by
    unfold S A
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hw,mul_pos hd hw]
  let θ := A a*S^2/(A a*S^2+4*d*‖F.g x‖^2)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ht₀ : θ*(A a*S^2+4*d*‖F.g x‖^2)=A a*S^2 := div_mul_cancel₀ _ (by positivity)
  have gain : (d*θ)^2*‖F.g x‖^2 < d*θ*A a*S^2/2 := by
    have hl : d*θ*‖F.g x‖^2 < A a*S^2/2 := by
      linarith only [ht₀,show 0 < θ*A a*S^2 by positivity,show 0 < A a*S^2 by positivity]
    linarith only [mul_lt_mul_of_pos_left hl (mul_pos hd ht)]
  have heq' : (w-a*S)^2+a*(S^2+d*(-2*w*S+A a*S^2)+d^2*‖F.g x‖^2)
      = d^2*(2*a*F.f x) + (1-A a*d*(1+d))*(1+d)*w^2/(a+1+d*A a) := by
    rw [hv,show (1-A a*d*(1+d))*(1+d)*w^2/(a+1+d*A a) =
      (1-A a*d*(1+d))*w*S by unfold S; ring]
    unfold A at *
    linear_combination (a*S-(1-d)*w) * heq
  rw [← heq']
  refine lt_of_le_of_lt (b:=(w-a*S)^2+a*(S^2+d*(-2*w*S+A a*S^2)+d^2*‖F.g x‖^2-
      d*θ*A a*S^2/2+(d*θ)^2*‖F.g x‖^2)) ?_
    (by linarith only [mul_lt_mul_of_pos_left gain ha])
  apply drop_error (k:=a*(d*S^2+errBudget S d ‖F.g x‖))
  intro ε he he'
  obtain ⟨Y,H⟩ := path_witness ha hd.le hS hs hv pl he he'
  have hmul := mul_le_mul_of_nonneg_left H ha.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne'] at hmul
  linarith only [hmul,mul_le_mul_of_nonneg_left (Y.two_samples hS hd he ht ht') ha.le]

/-- The explicit expression before taking the maximum with the quadratic branch. -/
def raw (a d : ℝ) := d^2+(1-A a*d*(1+d))*(1+d)/((1+a)*(a+1+d*A a))

lemma Pattern.lt_raw {r : ℝ} (C : Pattern a d r) (hd : 0 < d) (hd' : d < boundary a) :
    r^2 < raw a d := by
  have ha := C.pos
  have hA := apos ha
  have hp : 0 < 1-A a*d*(1+d) :=
    sub_pos.mpr (lt_of_not_ge (fun h => hd'.not_ge ((boundary_cmp ha hd.le).mpr h)))
  let x := C.iteratePt axes 0
  let G := C.model axes
  have hv : 2*a*G.f x = 1^2+a*‖G.g x‖^2 := by
    unfold G x
    rw [(C.hit axes 0).1,(C.hit axes 0).2,pow_zero]
    field_simp
  have hm : 1+a ≤ 2*a*G.f x := by
    rw [hv]
    unfold G x
    rw [(C.hit axes 0).1,gradAt,basis,C.gnorm axes (pow_pos C.rpos 0),pow_zero,mul_one,Msq]
    linarith only [mul_nonneg ha.le (sq_nonneg C.z)]
  have hn := simple_strict (F:=G) ha hd (C.chain axes).trace.objective_pl zero_lt_one hv
  have he : G.f (x-(1+d) • G.g x) = r^2*G.f x := by
    change G.f ((PL01.step G (1+d))^[1] x) = _
    unfold G x
    rw [C.trajectory,C.value,C.value,pow_one,pow_zero,one_mul]
  rw [he,one_pow,mul_one] at hn
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 2*a*G.f x)
  have hu := mul_le_mul_of_nonneg_left hm (show
    0 ≤ (1-A a*d*(1+d))*(1+d)/((1+a)*(a+1+d*A a)) by positivity)
  have heq : (1-A a*d*(1+d))*(1+d)/((1+a)*(a+1+d*A a))*(1+a) =
      (1-A a*d*(1+d))*(1+d)/(a+1+d*A a) := by field_simp
  rw [heq] at hu
  unfold raw
  linarith only [hu,hn]

def previous (p h : ℝ) := 1-p*h*(3-h-p)
def correction (p h : ℝ) := p*(h-1)*h*(1-p)^2/(2+(1+p)*(h-1))
def explicit (p h : ℝ) := max ((h-1)^2) (previous p h-correction p h)

lemma raw_eq (ha : 0 < a) (hd : 0 < d) :
    raw a d = previous (a/(1+a)) (1+d) - correction (a/(1+a)) (1+d) := by
  unfold raw previous correction A
  rw [add_sub_cancel_left]
  field_simp
  ring

theorem right_before (hp : 0 < p) (hp' : p < 1) :
    1+boundary (p/(1-p)) < 2-p := by
  have hn := sub_pos.mpr hp'
  have ha := div_pos hp hn
  have hA := apos ha
  have hb := boundary_pos ha
  have H : 1 < A (p/(1-p))*(1-p)*(1+(1-p)) := by
    unfold A
    field_simp
    linarith only [mul_pos hp hn]
  have hh := boundary_eq ha
  by_contra! he
  have hr : 1-p ≤ boundary (p/(1-p)) := by linarith only [he]
  have hm : A (p/(1-p))*(1-p)*(1+(1-p)) ≤
      A (p/(1-p))*boundary (p/(1-p))*(1+boundary (p/(1-p))) := by gcongr
  exact H.not_ge (hm.trans_eq hh)

theorem raw_strict (hp : 0 < p) (hp' : p < 1) (hh : 1 < h)
    (hh' : h < 1+boundary (p/(1-p))) :
    rate p h < previous p h - correction p h := by
  have ha := div_pos hp (sub_pos.mpr hp')
  have hd := sub_pos.mpr hh
  have hd' : h-1 < boundary (p/(1-p)) := by linarith only [hh']
  obtain ⟨C⟩ := middle_pattern ha hd hd'
  have H := C.lt_raw hd hd'
  rw [raw_eq ha hd,convert_p hp hp',add_sub_cancel] at H
  exact H

theorem rate_le_explicit (hp : 0 < p) (hp' : p < 1) (hh : 1 < h) :
    rate p h ≤ explicit p h := by
  have ha := div_pos hp (sub_pos.mpr hp')
  rcases lt_or_ge h (1+boundary (p/(1-p))) with ht|ht
  · exact le_max_of_le_right (raw_strict hp hp' hh ht).le
  · rw [rate,factor_high ha (by linarith)]
    exact le_max_left _ _

theorem explicit_lt_previous (hp : 0 < p) (hp' : p < 1) (hh : 1 < h) (hh' : h < 2-p) :
    explicit p h < previous p h := by
  have hn := sub_pos.mpr hp'
  have hd := sub_pos.mpr hh
  have hh₀ := zero_lt_one.trans hh
  apply max_lt
  · unfold previous
    linarith only [mul_pos (mul_pos hh₀ hn) (sub_pos.mpr hh')]
  · apply sub_lt_self
    unfold correction
    positivity

theorem strict_improvement (hp : 0 < p) (hp' : p < 1) (hh : 1 < h) (hh' : h < 2-p) :
    rate p h ≤ explicit p h ∧ explicit p h < previous p h :=
  ⟨rate_le_explicit hp hp' hh,explicit_lt_previous hp hp' hh hh'⟩

theorem explicit_exact (hp : 0 < p) (hp' : p < 1)
    (hh : 1+boundary (p/(1-p)) ≤ h) :
    explicit p h = (h-1)^2 ∧ rate p h = (h-1)^2 := by
  have ha := div_pos hp (sub_pos.mpr hp')
  have hA := apos ha
  have hd' : boundary (p/(1-p)) ≤ h-1 := by linarith only [hh]
  have hd := (boundary_pos ha).trans_le hd'
  have hu := (boundary_cmp ha hd.le).mp hd'
  have ht : raw (p/(1-p)) (h-1) ≤ (h-1)^2 := by
    unfold raw
    apply add_le_of_nonpos_right
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity)) (by positivity)
  rw [raw_eq ha hd,convert_p hp hp',add_sub_cancel] at ht
  rw [explicit,rate,factor_high ha hd',max_eq_left ht]
  exact ⟨rfl,rfl⟩

#print axioms strict_improvement
#print axioms raw_strict
end PL01
