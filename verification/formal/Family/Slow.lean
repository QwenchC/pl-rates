import Mathlib
/-! A compactly supported logarithmic cutoff for pasting local functions. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {δ : ℝ} {x y : E}

lemma pos_square (s : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^2) (2*max s 0) s := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const s ((0:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    exact congrArg (fun x : ℝ => x^2) (max_eq_right ht.le)
  · subst s
    rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,max_self,show (0:ℝ)^2=0 by norm_num,sub_zero,smul_eq_mul]
    have he : (fun t : ℝ => t⁻¹ * max t 0 ^ 2) = fun t => max t 0 := by
      funext t
      rcases le_or_gt t 0 with ht|ht
      · simp [max_eq_right ht]
      rw [max_eq_left ht.le]
      field_simp
    rw [he]
    simpa using ((show ContinuousAt (fun t : ℝ => max t 0) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
      simpa [Pi.pow_def] using (hasDerivAt_id' s).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    rw [max_eq_left ht.le]

def size (x : E) := 1+‖x‖^2
def root (δ : ℝ) (x : E) := max (1-δ*log (size x)) 0
def slow (δ : ℝ) (x : E) := root δ x ^ 2
def slope (δ : ℝ) (x : E) := (-4*δ) • (root δ x • ((size x)⁻¹ • x))

omit [InnerProductSpace ℝ E] in
lemma big (x : E) : 1 ≤ size x := le_add_of_nonneg_right (sq_nonneg _)
omit [InnerProductSpace ℝ E] in
lemma positive (x : E) : 0 < size x := zero_lt_one.trans_le (big x)

lemma slope_at [CompleteSpace E] (δ : ℝ) (x : E) :
    HasGradientAt (slow δ) (slope δ x) x := by
  have h1 := (((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq).const_add 1).log (positive x).ne'
  have h2 := (h1.const_mul δ).const_sub 1
  have h3 := (pos_square _).comp_hasFDerivAt x h2
  change HasFDerivAt (slow δ) _ x
  convert! h3 using 1
  ext v
  simp [slope,root,size,InnerProductSpace.toDual_apply_apply]
  ring

omit [InnerProductSpace ℝ E] in
lemma root_mem (hδ : 0 ≤ δ) (x : E) : root δ x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (mul_nonneg hδ (log_nonneg (big x)))) zero_le_one⟩

omit [InnerProductSpace ℝ E] in
lemma slow_mem (hδ : 0 ≤ δ) (x : E) : slow δ x ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,(sq_le_one_iff₀ (root_mem hδ x).1).2 (root_mem hδ x).2⟩
lemma at_origin (δ : ℝ) : slow δ (0:E)=1 ∧ slope δ (0:E)=0 := by
  simp [slow,slope,root,size]
omit [InnerProductSpace ℝ E] in
lemma slow_lt (hδ : 0 < δ) (h : x ≠ 0) : slow δ x < 1 := by
  have h1 : 1 < size x := lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr h))
  have h2 : root δ x < 1 :=
    max_lt (sub_lt_self _ (mul_pos hδ (log_pos h1))) zero_lt_one
  exact (sq_lt_one_iff₀ (root_mem hδ.le x).1).mpr h2

def radius (δ : ℝ) := exp (1/δ)

lemma slow_off (hδ : 0 < δ) (hx : radius δ ≤ ‖x‖) :
    slow δ x=0 ∧ slope δ x=0 := by
  have h1 : 1 ≤ ‖x‖ := (one_le_exp (by positivity : 0 ≤ 1/δ)).trans hx
  have h2 : 1/δ ≤ log (size x) :=
    (le_log_iff_exp_le (positive x)).mpr (hx.trans (by unfold size;nlinarith))
  have he : root δ x=0 := by
    rw [root,max_eq_right]
    rw [sub_nonpos,mul_comm]
    exact (div_le_iff₀ hδ).mp h2
  simp [slow,slope,he]

section
omit [InnerProductSpace ℝ E]

def rad (x y : E) := 1+‖x‖+‖y‖
lemma rad_left (x y : E) : 1+‖x‖ ≤ rad x y := le_add_of_nonneg_right (norm_nonneg _)
lemma rad_flip (x y : E) : rad x y = rad y x := by unfold rad;ring
lemma rad_right (x y : E) : 1+‖y‖ ≤ rad x y := by rw [rad_flip];exact rad_left _ _
lemma rad_big (x y : E) : 1 ≤ rad x y :=
  (le_add_of_nonneg_right (norm_nonneg x)).trans (rad_left x y)
lemma rad_pos (x y : E) : 0 < rad x y := zero_lt_one.trans_le (rad_big x y)

lemma inv_size (h : ‖x-y‖ ≤ 1) : (size x)⁻¹ ≤ 8/(rad x y)^2 := by
  have h1 := (abs_le.mp (abs_norm_sub_norm_le x y)).1
  have hr := rad_pos x y
  have hx := positive x
  rw [inv_le_iff_one_le_mul₀ hx]
  field_simp
  have hb : rad x y ≤ 2*(1+‖x‖) := by unfold rad;linarith
  have hh := pow_le_pow_left₀ hr.le hb 2
  unfold size
  nlinarith only [hh,sq_nonneg (‖x‖-1)]

lemma size_lip (x y : E) : |size x - size y| ≤ rad x y*‖x-y‖ := by
  rw [show size x - size y = (‖x‖+‖y‖)*(‖x‖-‖y‖) by unfold size;ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖+‖y‖)]
  exact mul_le_mul (by unfold rad;linarith) (abs_norm_sub_norm_le x y)
    (abs_nonneg _) (rad_pos _ _).le

lemma log_up (h : ‖x-y‖ ≤ 1) : log (size y)-log (size x) ≤ 8*‖x-y‖/rad x y := by
  have hx := positive x
  have hy := positive y
  have hr := rad_pos x y
  rw [← log_div hy.ne' hx.ne']
  apply (log_le_sub_one_of_pos (div_pos hy hx)).trans
  rw [show size y/size x - 1=(size y-size x)*(size x)⁻¹ by field_simp]
  refine le_trans ?_ (le_of_eq (show rad x y*‖x-y‖*(8/rad x y^2)=_ by field_simp))
  apply mul_le_mul _ (inv_size h) (by positivity) (by positivity)
  exact (le_abs_self _).trans (by rw [abs_sub_comm];exact size_lip _ _)

lemma root_lip (hd : 0 ≤ δ) (h : ‖x-y‖ ≤ 1) :
    |root δ x-root δ y| ≤ 8*δ*‖x-y‖/rad x y := by
  have hr := rad_pos x y
  have hl : |log (size x)-log (size y)| ≤ 8*‖x-y‖/rad x y := by
    rw [abs_sub_le_iff]
    refine ⟨?_,log_up h⟩
    rw [rad_flip,norm_sub_rev]
    exact log_up (by rwa [norm_sub_rev])
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show 1-δ*log (size x)-(1-δ*log (size y))= -(δ*(log (size x)-log (size y))) by ring,
      abs_neg,abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left hl hd).trans_eq (by ring)
  simp only [sub_self,abs_zero]
  positivity

lemma slow_lip (hd : 0 ≤ δ) (h : ‖x-y‖ ≤ 1) :
    |slow δ x-slow δ y| ≤ 16*δ*‖x-y‖/rad x y := by
  unfold slow
  rw [sq_sub_sq,abs_mul]
  have hb := root_mem hd x
  have hc := root_mem hd y
  have h1 : |root δ x+root δ y| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg hb.1 hc.1)]
    linarith only [hb.2,hc.2]
  rw [mul_comm]
  exact (mul_le_mul (root_lip hd h) h1 (abs_nonneg _) (by have :=rad_pos x y;positivity)).trans_eq
    (by ring)

end

lemma small_slope (hd : 0 ≤ δ) (h : ‖x-y‖ ≤ 1) :
    ‖slope δ x‖ ≤ 32*δ/rad x y := by
  have hr := rad_pos x y
  have h1 := root_mem hd x
  have h2 := positive x
  rw [slope,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hd,abs_of_nonneg h1.1,abs_of_pos (by positivity : 0 < (size x)⁻¹)]
  norm_num
  have h3 : ‖x‖ ≤ rad x y := by unfold rad;linarith [norm_nonneg y]
  refine le_trans ?_ (le_of_eq (show 4*δ*(1*(8/rad x y^2*rad x y))=32*δ/rad x y by
    field_simp;ring))
  gcongr
  · exact h1.2
  · exact inv_size h

omit [InnerProductSpace ℝ E] in
lemma inv_lip (h : ‖x-y‖ ≤ 1) :
    |(size x)⁻¹-(size y)⁻¹| ≤ 64*‖x-y‖/rad x y^3 := by
  have hx := positive x
  have hy := positive y
  have hr := rad_pos x y
  have hi := inv_size (x:=y) (y:=x) (by rwa [norm_sub_rev])
  rw [rad_flip] at hi
  rw [show (size x)⁻¹-(size y)⁻¹=(size y-size x)*(size x)⁻¹*(size y)⁻¹ by field_simp,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hy),abs_of_pos (inv_pos.mpr hx),abs_sub_comm]
  refine le_trans ?_ (le_of_eq (show rad x y*‖x-y‖*(8/rad x y^2)*(8/rad x y^2)=_ by field_simp;ring))
  gcongr
  · exact size_lip _ _
  · exact inv_size h

lemma smul_move (a b : ℝ) (u v : E) :
    ‖a • u-b • v‖ ≤ |a| *‖u-v‖+|a-b| *‖v‖ := by
  rw [show a • u-b • v=a • (u-v)+(a-b) • v by module]
  exact (norm_add_le _ _).trans (by simp only [norm_smul,Real.norm_eq_abs,le_refl])

lemma slope_lip (hd : δ ∈ Icc (0:ℝ) 1) (h : ‖x-y‖ ≤ 1) :
    ‖slope δ x-slope δ y‖ ≤ 544*δ*‖x-y‖/rad x y^2 := by
  have hx := positive x
  have hy := positive y
  have hr := rad_pos x y
  have hn := hd.1
  have hi := inv_size (x:=y) (y:=x) (by rwa [norm_sub_rev])
  rw [rad_flip] at hi
  have h1 : ‖y‖ ≤ rad x y := by unfold rad;linarith [norm_nonneg x]
  have h2 : ‖(size x)⁻¹ • x-(size y)⁻¹ • y‖ ≤ 72*‖x-y‖/rad x y^2 := by
    apply (smul_move _ _ _ _).trans
    rw [abs_of_pos (inv_pos.mpr hx)]
    refine le_trans ?_ (le_of_eq (show 8/rad x y^2*‖x-y‖+64*‖x-y‖/rad x y^3*rad x y=_
      by field_simp;ring))
    gcongr
    · exact inv_size h
    · exact inv_lip h
  have h3 : ‖(size y)⁻¹ • y‖ ≤ 8/rad x y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy)]
    exact (mul_le_mul hi h1 (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
  have h4 : |root δ x-root δ y| ≤ 8*‖x-y‖/rad x y := by
    refine (root_lip hn h).trans ?_
    have := hd.2
    gcongr
    linarith
  rw [slope,slope,← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  norm_num
  apply (mul_le_mul_of_nonneg_left (smul_move _ _ _ _) (by positivity : (0:ℝ) ≤ 4*δ)).trans
  rw [abs_of_nonneg (root_mem hn x).1]
  refine le_trans ?_ (le_of_eq (show 4*δ*(1*(72*‖x-y‖/rad x y^2)+
    (8*‖x-y‖/rad x y)*(8/rad x y))=_ by ring))
  gcongr
  exact (root_mem hn x).2

#print axioms slope_lip
end PL01.Family.Remote
