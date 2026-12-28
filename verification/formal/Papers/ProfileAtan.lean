import Papers.ProfileGain
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Profile
variable {p z v t c q x y r : ℝ} {Q Z : ℝ → ℝ}

def c₀ : ℝ := π/4
def error (x : ℝ) := x-arctan x
lemma cp : 0<c₀ := by unfold c₀;positivity
lemma cu : c₀<1 := by unfold c₀;linarith only [Real.pi_lt_four]

lemma nonneg_of_diff {f g : ℝ → ℝ} (hx : 0≤x) (hf : ∀ t,HasDerivAt f (g t) t)
    (hg : ∀ t,0≤g t) (hz : f 0=0) : 0≤f x := by
  rw [← hz]
  exact monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt)
    (fun t => by rw [(hf t).deriv];exact hg t) hx

lemma derror (x : ℝ) : HasDerivAt error (x^2/(1+x^2)) x := by
  convert! (hasDerivAt_id' x).sub (hasDerivAt_arctan x) using 1
  field_simp
  ring

lemma error_nonneg (hx : 0≤x) : 0≤error x :=
  nonneg_of_diff hx derror (fun _ => by positivity) (by simp [error])

lemma atan_remainder (hx : 0≤x) :
    |error x-(x^3/3-x^5/5)|≤x^7/7 := by
  have hd (t : ℝ) : HasDerivAt (fun y => error y-(y^3/3-y^5/5)) (t^6/(1+t^2)) t := by
    convert! (derror t).sub ((((hasDerivAt_id' t).pow 3).div_const 3).sub
      (((hasDerivAt_id' t).pow 5).div_const 5)) using 1
    norm_num
    field_simp
    ring
  rw [abs_of_nonneg (nonneg_of_diff hx hd (fun _ => by positivity) (by simp [error]))]
  apply sub_nonneg.mp
  apply nonneg_of_diff (f:=fun t => t^7/7-(error t-(t^3/3-t^5/5)))
    (g:=fun t => t^8/(1+t^2)) hx _ (fun _ => by positivity) (by norm_num [error])
  intro t
  convert! (((hasDerivAt_id' t).pow 7).div_const 7).sub (hd t) using 1
  norm_num
  field_simp
  ring

def zed (t : ℝ) := root (1-t)

lemma fixed (ht : t∈Ioc (0:ℝ) (1/2)) :
    zed t=t*(c₀+error (zed t)) ∧ c₀*t≤zed t ∧ zed t≤2*t := by
  have hp : 1-t∈Ico (0:ℝ) 1 := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have he := root_eq hp
  rw [sub_sub_cancel,div_mul_eq_mul_div,← eq_sub_iff_add_eq',div_eq_iff ht.1.ne'] at he
  have hz : 0<zed t := Profile.pos hp
  have h : zed t=t*(c₀+error (zed t)) := by
    unfold zed c₀ error
    linarith only [he]
  refine ⟨h,by linarith only [h,mul_nonneg ht.1.le (error_nonneg hz.le)],?_⟩
  have hh := mul_nonneg ht.1.le (arctan_nonneg.mpr hz.le)
  unfold error at h
  linarith only [h,hh,mul_le_mul_of_nonneg_left cu.le ht.1.le,mul_le_mul_of_nonneg_right ht.2 hz.le]

end PL01.Family.TwoQuery.Profile
