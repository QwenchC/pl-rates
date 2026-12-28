import Family.Limit
/-! A trigonometric sign certificate valid on both sides of zero curvature. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {v z t : ℝ}

def S (κ : Param) (z v : ℝ) :=
  κ.b*(v+z)*(1+z^2)-v*z/κ.a*(v+(2*κ.m-1)*z)
def xc (x : ℝ) := x*cos x / sin x

lemma sincos_lt (ht : 0 < t) : sin t*cos t < t := by
  have h := sin_lt (mul_pos (by norm_num : (0:ℝ)<2) ht)
  rw [sin_two_mul] at h
  linarith

lemma xc_anti : StrictAntiOn xc (Ioo 0 (π/2)) := by
  have hd : ∀ x ∈ Ioo (0:ℝ) (π/2), HasDerivAt xc ((sin x*cos x-x)/(sin x)^2) x := by
    intro x hx
    have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
    convert ((hasDerivAt_id' x).mul (hasDerivAt_cos x)).div (hasDerivAt_sin x) hs.ne' using 1 <;> try rfl
    congr 1
    simp only [Pi.mul_apply]
    linear_combination x * sin_sq_add_cos_sq x
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hh := interior_subset hx
  have hs := sin_pos_of_pos_of_lt_pi hh.1 (by linarith [hh.2,pi_pos])
  rw [(hd x hh).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (sincos_lt hh.1)) (sq_pos_of_pos hs)

lemma xc_atan (hz : z < v) :
    xc (arctan v-arctan z)*(v-z) = (arctan v-arctan z)*(1+z*v) := by
  have hm := Mpos v
  have hn := Mpos z
  have hp := sub_pos.mpr hz
  rw [xc,cos_sub,sin_sub,sin_arctan,sin_arctan,cos_arctan,cos_arctan]
  change (arctan v-arctan z)*(1/M v*(1/M z)+v/M v*(z/M z))/
      (v/M v*(1/M z)-1/M v*(z/M z))*(v-z) = _
  rw [show v/M v*(1/M z)-1/M v*(z/M z) = (v-z)/(M v*M z) by field_simp]
  field_simp

lemma sign_identity (κ : Param) (z v : ℝ) :
    (κ.b+z*v)*(v+(2*κ.m-1)*z)-κ.b*(v-z)*(κ.n+z*(v+κ.m*z)) = κ.m*S κ z v := by
  have ha := κ.ha
  unfold Param.n S
  field_simp
  linear_combination -v*z*(v+(2*κ.m-1)*z) * κ.brel

lemma xc_diff (κ : Param) (hz : z < v) (ht : z < target κ z v)
    (h : angle κ z v=arctan (target κ z v)) :
    let φ := arctan (target κ z v)-arctan z
    let ψ := arctan (v/κ.K)-arctan (z/κ.K)
    κ.b*(v-z)*(v+(2*κ.m-1)*z)*(xc ψ-xc φ) = φ*(κ.m*S κ z v) := by
  intro φ ψ
  have hK := κ.Kpos
  have h1 : κ.K*ψ=φ := by unfold ψ φ;unfold angle at h;linarith only [h]
  have h2 : κ.b*(v-z)*xc ψ = φ*(κ.b+z*v) := by
    have hj := xc_atan (div_lt_div_of_pos_right hz hK)
    change xc ψ*(v/κ.K-z/κ.K)=ψ*(1+z/κ.K*(v/κ.K)) at hj
    field_simp at hj
    rw [← h1,← κ.Ksq]
    linear_combination κ.K*hj
  have h3 : (v+(2*κ.m-1)*z)*xc φ=φ*(κ.n+z*(v+κ.m*z)) := by
    have hj := xc_atan ht
    change xc φ*(target κ z v-z)=φ*(1+z*target κ z v) at hj
    have he := target_mul κ z v
    unfold Param.n at he ⊢
    linear_combination (1-κ.m)*hj-(xc φ-φ*z)*he
  rw [← sign_identity]
  linear_combination (v+(2*κ.m-1)*z)*h2 - κ.b*(v-z)*h3
lemma S_nonzero (hm : κ.m ≠ 0) (hz : 0 ≤ z) (hv : z < v) (ht : z < target κ z v)
    (h : angle κ z v=arctan (target κ z v)) : 0 < S κ z v := by
  let φ := arctan (target κ z v)-arctan z
  let ψ := arctan (v/κ.K)-arctan (z/κ.K)
  have hK := κ.Kpos
  have h1 : κ.K*ψ=φ := by unfold ψ φ;unfold angle at h;linarith only [h]
  have hφ : φ ∈ Ioo (0:ℝ) (π/2) := ⟨sub_pos.mpr (arctan_strictMono ht),
    (sub_le_self _ (arctan_nonneg.mpr hz)).trans_lt (arctan_lt_pi_div_two _)⟩
  have hψ : ψ ∈ Ioo (0:ℝ) (π/2) := ⟨sub_pos.mpr (arctan_strictMono
    (div_lt_div_of_pos_right hv hK)),(sub_le_self _ (arctan_nonneg.mpr
      (div_nonneg hz hK.le))).trans_lt (arctan_lt_pi_div_two _)⟩
  have hw : 0 < v+(2*κ.m-1)*z := by
    have hh := (lt_div_iff₀ κ.npos).mp ht
    unfold Param.n at hh
    linarith only [hh]
  have hh := mul_pos (mul_pos κ.bpos (sub_pos.mpr hv)) hw
  have he := xc_diff κ hv ht h
  change _ * (xc ψ-xc φ) = φ*(κ.m*S κ z v) at he
  rcases lt_or_gt_of_ne hm with hl|hl
  · have hp : φ < ψ := by linarith only [h1,mul_lt_mul_of_pos_right (Param.K_lt hl) hψ.1]
    have h2 := mul_neg_of_pos_of_neg hh (sub_neg.mpr (xc_anti hφ hψ hp))
    rw [he] at h2
    exact pos_of_mul_neg_right (neg_of_mul_neg_right h2 hφ.1.le) hl.le
  · have hp : ψ < φ := by linarith only [h1,mul_lt_mul_of_pos_right (Param.K_gt hl) hψ.1]
    have h2 := mul_pos hh (sub_pos.mpr (xc_anti hψ hφ hp))
    rw [he] at h2
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 hφ.1.le) hl.le

lemma S_zero (hm : κ.m=0) (hz : z < v) (h : F κ z v=0) : 0 < S κ z v := by
  have ha := κ.ha
  have hp := Mpos v
  have hq := Mpos z
  have hi := sincos_lt (sub_pos.mpr (arctan_strictMono hz))
  have he : κ.a*S κ z v/((1+v^2)*(1+z^2)) + κ.a*F κ z v =
      (arctan v-arctan z-sin (arctan v-arctan z)*cos (arctan v-arctan z))/2 := by
    rw [F,ite_eq_left hm,S,(Param.zero_m hm).1,hm,J,J,sin_sub,cos_sub,
      sin_arctan,sin_arctan,cos_arctan,cos_arctan]
    change _ = (arctan v-arctan z-(v/M v*(1/M z)-1/M v*(z/M z))*
      (1/M v*(1/M z)+v/M v*(z/M z)))/2
    field_simp
    simp only [Msq]
    ring
  rw [h,mul_zero,add_zero] at he
  have hl := he.trans_gt (div_pos (sub_pos.mpr hi) (by norm_num))
  rw [lt_div_iff₀ (by positivity),zero_mul] at hl
  exact pos_of_mul_pos_right hl ha.le

lemma S_pos (κ : Param) (hz : 0 ≤ z) : 0 < S κ z (root κ z) := by
  by_cases hm : κ.m=0
  · exact S_zero hm (root_gt κ hz) (root_eq κ hz)
  · exact S_nonzero hm hz (root_gt κ hz) (tau_gt κ hz) (root_angle κ hz)

#print axioms S_pos
end PL01.Family
