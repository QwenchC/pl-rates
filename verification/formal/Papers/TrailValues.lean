import Papers.TrailInterior
import Papers.TrailAsymptotic
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds
lemma sum₂ (a : ℝ) (h : 0<a) (ha : a^2=1/2) :
    (a^2*(1+1/4)-3/8)/(a+a)+(-a/2-3/8-a^2/4)/(1+1)= -1/4 := by
  rw [ha]
  field_simp
  linarith only [ha]
lemma sum₃ (a : ℝ) (h : 0<a) (ha : a^2=1/2) :
    (a^2*(a*W a/2+1/4)-W a/8)/(a+a)+(-a/2-W a/8-a^2/4)/(1+1)= -a*W a/8 := by
  rw [ha]
  unfold W
  field_simp
  have hh : a^3=a/2 := by linear_combination a*ha
  linarith only [ha,hh]

lemma U₂limit : (bi a₀ K₂ 0).top=C₂ := by
  have h := Parameter.at_zero (bi a₀ K₂ 0) a_pos
  simp only [Parameter.atη,bi] at h
  rw [sum₂ _ a_pos a_sq] at h
  unfold bi
  rw [h,show a₀+1+a₀=W a₀ by unfold W;ring,C₂]
  apply mul_right_cancel₀ k₂pos.ne'
  rw [add_mul,div_mul_cancel₀ _ k₂pos.ne']
  linear_combination -2*W a₀*k₂cube

lemma U₃limit : (Seeds.tri a₀ K₃ 0).top=C₃ := by
  have h := Parameter.at_zero (Seeds.tri a₀ K₃ 0) a_pos
  simp only [Parameter.atη,Seeds.tri] at h
  rw [sum₃ _ a_pos a_sq] at h
  unfold Seeds.tri
  rw [h,show a₀+1+a₀=W a₀ by unfold W;ring,C₃]
  apply mul_right_cancel₀ k₃pos.ne'
  rw [add_mul,div_mul_cancel₀ _ k₃pos.ne']
  have he := (eq_div_iff a_pos.ne').mp k₃cube
  linear_combination -W a₀^2*he

lemma upper₂ : Accurate (curve fun η => (bi a₀ K₂ η).top) C₂ := by
  rw [←U₂limit]
  exact series_bound (f:=fun η => (bi a₀ K₂ η).top)
    (Parameter.smooth (bi a₀ K₂ 0) a_pos)

lemma upper₃ : Accurate (curve fun η => (Seeds.tri a₀ K₃ η).top) C₃ := by
  rw [←U₃limit]
  exact series_bound (f:=fun η => (Seeds.tri a₀ K₃ η).top)
    (Parameter.smooth (Seeds.tri a₀ K₃ 0) a_pos)

end PL01.Family.Coin.Trails
