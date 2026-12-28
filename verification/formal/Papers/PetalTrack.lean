import Papers.PetalGrowth
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C H K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}

def track (a r : ℝ) (P : Space) (T : ℝ → Space) (t : ℝ) :=
  P-a⁻¹ • (∫ u in t..r,T u)
@[simp] lemma track_tip (a r : ℝ) (P : Space) (T : ℝ → Space) :
    track a r P T r=P := by simp [track]

lemma track_change (H : Continuous T) (a r : ℝ) (P : Space) (u t : ℝ) :
    track a r P T t-track a r P T u=a⁻¹ • (∫ v in u..t,T v) := by
  rw [track,track,← intervalIntegral.integral_add_adjacent_intervals
    (H.intervalIntegrable u t) (H.intervalIntegrable t r),smul_add]
  abel

lemma Run.fast (H : Run T 0 r) (ha : 0<a) (P : Space) : Planar.fast a r (track a r P T) := by
  intro u hu t ht
  have h : ‖∫ v in t..u,T v‖≤1*|u-t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun _ hv => (H.norm _ (uIcc_subset_Icc ht hu (uIoc_subset_uIcc hv))).le)
  rw [track_change H.cont,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha,div_eq_inv_mul]
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma track_deriv (H : Continuous T) (a r : ℝ) (P : Space) (t : ℝ) :
    HasDerivAt (track a r P T) (a⁻¹ • T t) t := by
  have h := intervalIntegral.integral_hasDerivAt_left (H.intervalIntegrable t r)
    H.stronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt
  simpa only [track,smul_neg,neg_neg] using! (h.fun_const_smul a⁻¹).const_sub P

lemma track_co (H : Continuous T) (a r : ℝ) (P : Space) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => track a r P T s i) (T t i/a) t := by
  have h := (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (track_deriv H a r P t)
  rw [div_eq_inv_mul]
  exact h

lemma track_component (H : Continuous T) (a r : ℝ) (P : Space) (i : Fin 3) (t : ℝ) :
    track a r P T t i=P i-(∫ x in t..r,T x i)/a := by
  have h : (∫ x in t..r,T x i)=(∫ x in t..r,T x) i :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).intervalIntegral_comp_comm (H.intervalIntegrable t r)
  rw [h,div_eq_inv_mul]
  rfl

lemma track_loss (H : Continuous T) (a r : ℝ) (P G : Space) (t : ℝ) :
    Planar.cost a t-⟪G,track a r P T t⟫=Planar.cost a r-⟪G,P⟫-loss T G t r/a := by
  have he : (∫ x in t..r,⟪G,T x⟫)=⟪G,∫ x in t..r,T x⟫ :=
    (innerSL ℝ G).intervalIntegral_comp_comm (H.intervalIntegrable t r)
  rw [track,inner_sub_right,real_inner_smul_right,loss,intervalIntegral.integral_sub
    (continuous_id'.intervalIntegrable _ _) ((continuous_const.inner H).intervalIntegrable _ _),
    integral_id,he,Planar.cost,Planar.cost]
  ring

lemma Limit.bound (H : Limit T r G d) (hc : Continuous T) (ha : 0<a) (P : Space)
    (ht : t∈Icc 0 r) :
    Planar.cost a r-⟪G,P⟫-d/a ≤ Planar.cost a t-⟪G,track a r P T t⟫ := by
  rw [track_loss hc]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (H _ ht) ha.le) _

end PL01.Family.TwoQuery.Pattern
