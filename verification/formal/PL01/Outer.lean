import PL01.Comparison
/-! Reduction to positive excess, and the two quadratic regimes. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma grad_scale {f : E → ℝ} {g x : E} (hg : HasGradientAt f g x) (r : ℝ) :
    HasGradientAt (fun v => r*f v) (r • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smulₛₗ]
  simpa using hg.hasFDerivAt.const_mul r

def Smooth.scale (F : Smooth E) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Smooth E where
  f v := r*F.f v
  g v := r • F.g v
  grad v := grad_scale (F.grad v) r
  lip x y := by
    rw [← smul_sub, norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr').trans (F.lip x y)

lemma PL.scale {F : Smooth E} {p r : ℝ} (pl : PL F p) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    PL (F.scale hr hr') (r*p) := by
  intro x
  change 2*(r*p)*(r*F.f x) ≤ ‖r • F.g x‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  linarith only [mul_le_mul_of_nonneg_left (pl x) (sq_nonneg r)]

def quad (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : Smooth E where
  f x := s/2*‖x‖^2
  g x := s • x
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert ((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.const_mul (s/2)) using 1
    all_goals try rfl
    ext v
    simp
    ring
  lip x y := by
    rw [← smul_sub, norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_of_le_one_left (norm_nonneg _) hs'

lemma quad_pl {p s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : p ≤ s) :
    PL (quad E hs hs') p := by
  intro x
  change 2*p*(s/2*‖x‖^2) ≤ ‖s • x‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hs (sq_nonneg ‖x‖))]

lemma quad_step {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (x : E) (h : ℝ) :
    let F := quad E hs hs'
    F.f (x-h • F.g x) = (1-h*s)^2*F.f x := by
  change s/2*‖x-h • s • x‖^2 = (1-h*s)^2*(s/2*‖x‖^2)
  rw [smul_smul, show x-(h*s) • x = (1-h*s) • x by module, norm_smul,Real.norm_eq_abs, mul_pow, sq_abs]
  ring

variable {F : Smooth E} {x : E} {a w d r : ℝ}

def PositiveBound (a d r : ℝ) (F : Smooth E) (x : E) : Prop :=
  ∀ w : ℝ, 0 < w → w ≤ ‖F.g x‖ → 2*a*F.f x = w^2+a*‖F.g x‖^2 →
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x

lemma of_positive (ha : 0 < a) (hd : d ∈ Icc (0:ℝ) 1)
    (hdf : d^2 ≤ r^2) (pl : PL F (a/(1+a))) (hf : 0 ≤ F.f x)
    (H : PositiveBound a d r F x) :
    F.f (x-(1+d) • F.g x) ≤ r^2*F.f x := by
  rcases le_or_gt (2*F.f x) (‖F.g x‖^2) with h|h
  · have hv := (le_abs_self _).trans (F.quadratic x (-(1+d) • F.g x))
    rw [neg_smul,← sub_eq_add_neg,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hd.1] : 0 ≤ 1+d)] at hv
    have hh : 0 ≤ 1-d^2 := by nlinarith [hd.1,hd.2]
    linarith only [hv,mul_le_mul_of_nonneg_left h hh,mul_le_mul_of_nonneg_right hdf hf]
  · let w := Real.sqrt (2*a*F.f x-a*‖F.g x‖^2)
    have hp : 0 < 2*a*F.f x-a*‖F.g x‖^2 := by linarith [mul_lt_mul_of_pos_left h ha]
    have hw := Real.sqrt_pos.mpr hp
    have he : 2*a*F.f x = w^2+a*‖F.g x‖^2 := by
      unfold w
      rw [Real.sq_sqrt hp.le]
      ring
    refine H w hw ?_ he
    apply (sq_le_sq₀ hw.le (norm_nonneg _)).mp
    have hh := pl x
    field_simp at hh
    linarith only [he,hh]

lemma simple_bound (ha : 0 < a) (hd : 0 ≤ d)
    (pl : PL F (a/(1+a))) (hw : 0 < w)
    (hv : 2*a*F.f x = w^2+a*‖F.g x‖^2) :
    2*a*F.f (x-(1+d) • F.g x) ≤ d^2*(2*a*F.f x) +
      (1-A a*d*(1+d))*(1+d)*w^2/(a+1+d*A a) := by
  have hA := apos ha
  let S := (1+d)*w/(a+1+d*A a)
  have hS : 0 < S := by unfold S; positivity
  have heq : (a+1+d*A a)*S = (1+d)*w := mul_div_cancel₀ _ (by positivity)
  have hs : a*S < w := by
    unfold S A
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hw,mul_nonneg hd hw.le]
  apply drop_error (k:=a*(d*S^2+errBudget S d ‖F.g x‖))
  intro ε he he'
  obtain ⟨Y,h⟩ := path_witness ha hd hS hs hv pl he he'
  have ht := right_mem_Icc.mpr hS.le
  have y := Y.obs S ht
  have z := pow_le_pow_left₀ (norm_nonneg _) (Y.bound ht) 2
  have hh : ‖Y.Y S+d • F.g x‖^2 ≤ (1+d/2)*S^2+
      d*(-2*w*S+a*S^2+ε*S^2)+d^2*‖F.g x‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (F.g x) (Y.Y S),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_left y hd,
      mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 1+d/2)]
  have heq' : (w-a*S)^2+a*((1+d/2)*S^2+d*(-2*w*S+a*S^2)+d^2*‖F.g x‖^2)
      = d^2*(2*a*F.f x) + (1-A a*d*(1+d))*(1+d)*w^2/(a+1+d*A a) := by
    rw [hv,show (1-A a*d*(1+d))*(1+d)*w^2/(a+1+d*A a) =
      (1-A a*d*(1+d))*w*S by unfold S; ring]
    unfold A at *
    linear_combination (a*S-(1-d)*w) * heq
  have hmul := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne'] at hmul
  linarith only [hmul,mul_le_mul_of_nonneg_left hh ha.le,heq']

theorem high_step (ha : 0 < a) (hd : d ∈ Icc (0:ℝ) 1)
    (hc : 1 ≤ A a*d*(1+d)) (pl : PL F (a/(1+a))) (hf : 0 ≤ F.f x) :
    F.f (x-(1+d) • F.g x) ≤ d^2*F.f x := by
  apply of_positive ha hd le_rfl pl hf
  intro w hw _ hv
  have hA := apos ha
  have hd0 := hd.1
  have h := simple_bound ha hd0 pl hw hv
  have hn : (1-A a*d*(1+d))*(1+d)*w^2/(a+1+d*A a) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (by positivity)) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  linarith only [h,hn]

lemma unit_step (ha : 0 < a) (pl : PL F (a/(1+a))) (hf : 0 ≤ F.f x) :
    F.f (x-F.g x) ≤ (1-a/(1+a))^2*F.f x := by
  have rd : (0:ℝ)^2 ≤ (1-a/(1+a))^2 := by simpa using sq_nonneg (1-a/(1+a))
  suffices PositiveBound a 0 (1-a/(1+a)) F x by
    simpa using of_positive ha (by constructor <;> norm_num : (0:ℝ) ∈ Icc 0 1) rd pl hf this
  intro w hw hm hv
  have h := simple_bound ha (le_refl (0:ℝ)) pl hw hv
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,zero_add,sub_zero,
    one_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  rw [add_zero]
  refine h.trans ?_
  rw [mul_left_comm (2*a),hv]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hm 2) (show 0 ≤ a*(1+a) by positivity)]

theorem low_step {p h : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hh : 0 < h) (hh' : h ≤ 1) (pl : PL F p) (hf : 0 ≤ F.f x) :
    F.f (x-h • F.g x) ≤ (1-h*p)^2*F.f x := by
  let a := (h*p)/(1-h*p)
  have h1 : h*p < 1 := (mul_le_of_le_one_left hp.le hh').trans_lt hp'
  have ha : 0 < a := div_pos (by positivity) (sub_pos.mpr h1)
  have h2 : a/(1+a) = h*p := by
    rw [div_eq_iff (by positivity)]
    unfold a
    have : 0 < 1-h*p := sub_pos.mpr h1
    field_simp
    ring
  have hpl := pl.scale hh.le hh'
  rw [← h2] at hpl
  have h3 := unit_step ha hpl (x:=x) (mul_nonneg hh.le hf)
  rw [h2] at h3
  change h*F.f (x-h • F.g x) ≤ (1-h*p)^2*(h*F.f x) at h3
  exact le_of_mul_le_mul_left (by linarith only [h3]) hh

#print axioms high_step
#print axioms low_step
end PL01
