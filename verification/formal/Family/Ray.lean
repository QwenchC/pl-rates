import Family.Radii
/-! Right boundary and the equation on rays, including the convex limit. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {q z : ℝ}

def B (κ : Param) := κ.a+κ.n
def boundary (κ : Param) := (√(B κ^2+4*κ.A)-B κ)/(2*κ.A)
def quadPoly (κ : Param) (q : ℝ) := B κ*q+κ.A*q^2
lemma Bpos (κ : Param) : 0 < B κ := add_pos κ.ha κ.npos

lemma boundary_pos (κ : Param) : 0 < boundary κ := by
  have hA := κ.Apos
  apply div_pos _ (by positivity)
  rw [sub_pos]
  apply (sq_lt_sq₀ (Bpos κ).le (by positivity)).mp
  rw [sq_sqrt (by positivity)]
  linarith

lemma boundary_eq (κ : Param) : quadPoly κ (boundary κ) = 1 := by
  have hA := κ.Apos
  have h := sq_sqrt (show 0 ≤ B κ^2+4*κ.A by positivity)
  unfold boundary quadPoly
  field_simp
  linarith only [h]

lemma poly_mono (κ : Param) : StrictMonoOn (quadPoly κ) (Ici 0) := by
  intro x hx y hy hxy
  unfold quadPoly
  exact add_lt_add (mul_lt_mul_of_pos_left hxy (Bpos _))
    (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx hy).mpr hxy) κ.Apos)

lemma boundary_lt (κ : Param) : boundary κ < 1 := by
  apply ((poly_mono κ).lt_iff_lt (boundary_pos κ).le (show (0:ℝ) ≤ 1 by norm_num)).mp
  rw [boundary_eq,quadPoly,B,Param.n,Param.A]
  linarith only [κ.ha]

lemma boundary_k (κ : Param) : 0 < 1+κ.m*boundary κ := by
  have h := boundary_eq κ
  rw [quadPoly,B,Param.n] at h
  have hb := boundary_pos κ
  linarith only [h,hb,mul_pos κ.ha hb,mul_pos κ.Apos (sq_pos_of_pos hb)]

lemma k_before (κ : Param) (hq : 0 < q) (hl : q < boundary κ) :
    0 < 1+κ.m*q := by
  rcases le_or_gt 0 κ.m with h|h
  · positivity
  linarith only [boundary_k κ,mul_lt_mul_of_neg_left hl h]

def rayLimit (κ : Param) (q : ℝ) := (1-quadPoly κ q)/(κ.a*(1+κ.m*q))

lemma target_ray (κ : Param) (hq : 0 < q) (hz : 0 < z) :
    target κ z (z/q)=z*(1+κ.m*q)/(q*κ.n) := by
  have := κ.npos
  rw [target];field_simp

lemma ray_rewrite (hm : κ.m ≠ 0) (hq : 0 < q) (hk : 0 < 1+κ.m*q) (hz : 0 < z) :
    F κ z (z/q) = (κ.K*(arctan (κ.K/z)-arctan (κ.K*q/z))-
      arctan (1/z)+arctan ((q*κ.n/(1+κ.m*q))/z))/κ.m := by
  have hK := κ.Kpos
  have hn := κ.npos
  have he : κ.K/z = (z/κ.K)⁻¹ := by field_simp
  have he' : κ.K*q/z = (z/q/κ.K)⁻¹ := by field_simp
  have he'' : q*κ.n/(1+κ.m*q)/z = (z*(1+κ.m*q)/(q*κ.n))⁻¹ := by field_simp
  rw [F,ite_eq_right hm,angle,target_ray _ hq hz,he,he',he'',one_div,
    arctan_inv_of_pos (by positivity),arctan_inv_of_pos (by positivity),
    arctan_inv_of_pos (by positivity),arctan_inv_of_pos (by positivity)]
  ring

lemma ray_not_zero (hm : κ.m ≠ 0) (hq : 0 < q) (hk : 0 < 1+κ.m*q) :
    Tendsto (fun z : ℝ => z*F κ z (z/q)) atTop (𝓝 (rayLimit κ q)) := by
  have h := (((((atan_ray κ.K).sub (atan_ray (κ.K*q))).const_mul κ.K).sub
    (atan_ray 1)).add (atan_ray (q*κ.n/(1+κ.m*q)))).div_const κ.m
  have he : (κ.K*(κ.K-κ.K*q)-1+q*κ.n/(1+κ.m*q))/κ.m = rayLimit κ q := by
    have ha := κ.ha
    have hK := κ.Krel
    unfold rayLimit quadPoly
    rw [div_eq_div_iff hm (mul_pos ha hk).ne',mul_comm κ.a (1+κ.m*q),← mul_assoc,add_mul,
      div_mul_cancel₀ _ hk.ne']
    unfold B Param.n Param.A at *
    linear_combination (1-q)*(1+κ.m*q)*hK
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [ray_rewrite hm hq hk hz]
  ring
lemma ray_zero (hm : κ.m=0) (hq : 0 < q) :
    Tendsto (fun z : ℝ => z*F κ z (z/q)) atTop (𝓝 (rayLimit κ q)) := by
  have hr (t c : ℝ) :
      Tendsto (fun z : ℝ => c/(1+(t/z)^2)) atTop (𝓝 c) := by
    have h : Tendsto (fun z : ℝ => t/z) atTop (𝓝 0) := tendsto_id.const_div_atTop t
    simpa using! (tendsto_const_nhds (x:=c)).div ((h.pow 2).const_add 1) (by norm_num)
  have h := (((((atan_ray 1).sub (atan_ray q)).add (hr 1 1)).sub (hr q q)).div_const
    (2*κ.a)).sub (hr q (q+q^2))
  have he : (1-q+1-q)/(2*κ.a)-(q+q^2)=rayLimit κ q := by
    have ha := κ.ha
    rw [rayLimit,quadPoly,B,Param.n,Param.A,hm]
    simp only [zero_mul,add_zero,sub_zero,mul_one]
    field_simp
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  simp only [F,ite_eq_left hm,J]
  rw [show q/z=(z/q)⁻¹ by field_simp,one_div,arctan_inv_of_pos hz,arctan_inv_of_pos (by positivity)]
  have := κ.ha
  field_simp
  ring

lemma ray_limit (κ : Param) (hq : 0 < q) (hk : 0 < 1+κ.m*q) :
    Tendsto (fun z : ℝ => z*F κ z (z/q)) atTop (𝓝 (rayLimit κ q)) := by
  by_cases hm : κ.m=0
  · exact ray_zero hm hq
  exact ray_not_zero hm hq hk

#print axioms ray_limit
end PL01.Family
