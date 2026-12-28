import Papers.Master
/-! Paper III. Error energy. The scalar proof does not require differentiating
a vector-valued Lipschitz curve in an arbitrary Hilbert space. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}
variable {ι : Type*} [Fintype ι] {R A : ℝ} {X : ℝ → E}
namespace Gauge
variable (P : Gauge ι a) (d : ι → Site E)

variable {t : ℝ}

omit [CompleteSpace E] in
lemma at_velocity (ha : 0<a) (hω : 0<P.ω t) {v : E} (hv : HasDerivAt X v t) (A : ℝ) :
    P.rest d A X t =
      a/2 * P.ω t * ‖v-(a*P.ω t)⁻¹ • P.drift d t‖^2 + P.ω t * (A-a*‖v‖^2/2) := by
  have hp : P.power d X t=⟪P.drift d t,v⟫ := by
    rw [power,drift,combine,sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hd : HasDerivAt (plane (d j) X) ⟪(d j).g,v⟫ t := by
      have hj := (HasDerivAt.inner ℝ (hasDerivAt_const t (d j).g) (hv.sub_const (d j).y)).const_add (d j).rest
      unfold plane Site.test
      simpa using hj
    rw [hd.deriv,real_inner_smul_left]
  rw [rest,hp,norm_sub_sq_real,real_inner_smul_right,real_inner_comm (P.drift d t) v,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,quadratic]
  field_simp
  ring

omit [CompleteSpace E] in
lemma tilt (H : Speed R X) (y : E) (c : ℝ) :
    ∀ᵐ t ∂timeMeasure, P.power d X t + c*deriv (fun r => ⟪y,X r⟫) t ≤
      ‖P.drift d t + c • y‖ * R := by
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  have hd : ∀ᵐ t, ∀ j, t ∈ uIcc (0:ℝ) 1 → DifferentiableAt ℝ (plane (d j) X) t :=
    ae_all_iff.mpr fun _ => (H.ac _).ae_differentiableAt
  have hp : AbsolutelyContinuousOnInterval (fun r => ⟪y,X r⟫) 0 1 := by
    have h := H.ac (⟨y,‖y‖^2/2,y⟩ : Site E)
    unfold plane Site.test Site.y Site.rest at h
    simpa using h
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff];simp
  filter_upwards [hd,hp.ae_differentiableAt,h1] with t ht hv hne
  intro h
  have h' : t ∈ Ioo (0:ℝ) 1 := ⟨h.1,lt_of_le_of_ne h.2 hne⟩
  have hx : t ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one];exact Ioo_subset_Icc_self h'
  let f := ∑ j, (fun u => P.W j t * plane (d j) X u)
  have hf : HasDerivAt f (P.power d X t) t :=
    HasDerivAt.sum fun j _ => (ht j hx).hasDerivAt.const_mul _
  have hk := hf.add ((hv hx).hasDerivAt.const_mul c)
  rw [← hk.deriv]
  apply le_trans (Real.le_norm_self _)
  apply norm_deriv_le_of_lip' (mul_nonneg (norm_nonneg _) H.1)
  filter_upwards [Icc_mem_nhds h'.1 h'.2] with u hu
  have he : f u - f t = ⟪P.drift d t,X u-X t⟫ := by
    simp only [f,Finset.sum_apply,← Finset.sum_sub_distrib,← mul_sub,
      plane_sub,drift,combine,sum_inner,real_inner_smul_left]
  have he' : f u + c*⟪y,X u⟫ - (f t+c*⟪y,X t⟫) = ⟪P.drift d t+c • y,X u-X t⟫ := by
    rw [inner_add_left,real_inner_smul_left,← he,inner_sub_right]
    ring
  change ‖f u + c*⟪y,X u⟫ - (f t+c*⟪y,X t⟫)‖ ≤ _
  rw [he',Real.norm_eq_abs,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (H.2 u hu t (Ioo_subset_Icc_self h')) (norm_nonneg _)).trans_eq
      (by ring))

def coefficient (j : ι) (t : ℝ) := P.W j t/(a*P.ω t)

omit [CompleteSpace E] in
lemma mixed (y : E) (t : ℝ) :
    ⟪P.drift d t,y⟫/(a*P.ω t) = ∑ j,P.coefficient j t * ⟪(d j).g,y⟫ := by
  rw [drift,combine,sum_inner,Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by rw [real_inner_smul_left,coefficient];ring)

omit [CompleteSpace E] in
lemma control (H : Speed R X) (ha : 0<a) (hr : a*R^2/2=A) (hb : 0<b) (y : E) :
    ∀ᵐ t ∂timeMeasure, b ≤ P.ω t →
    a*b*(deriv (fun u => ⟪y,X u⟫) t - ∑ j,P.coefficient j t * ⟪(d j).g,y⟫)
      ≤ P.rest d A X t + (a*b/2)*‖y‖^2 := by
  filter_upwards [P.tilt d H y (a*b)] with t ht
  intro hω
  have hz := hb.trans_le hω
  have h := young ha hz hr ht
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right] at h
  rw [← P.mixed d y,rest,quadratic]
  have hh : (a*b)^2*‖y‖^2/(2*a*P.ω t) ≤ a*b/2*‖y‖^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hω (show 0 ≤ a^2*b*‖y‖^2 by positivity)]
  rw [add_div,add_div] at h
  have he : 2*(a*b*⟪P.drift d t,y⟫)/(2*a*P.ω t) =
      a*b*(⟪P.drift d t,y⟫/(a*P.ω t)) := by field_simp
  linarith only [h,hh,he]

end Gauge
end TwoQuery.Dual
end PL01.Family
