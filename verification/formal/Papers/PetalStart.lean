import Papers.Geometry
import Papers.Uniform
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C H K R V α β γ δ ε ρ σ τ ξ : ℝ}

def reach (v h : ℝ) := v/√(1+(v*h)^2)
def cap (v t : ℝ) := √(1-(t/v)^2)
def angle (v h k : ℝ) := v*(arctan (v*h)-arctan (v*k))
def m₀ (v h k : ℝ) := (angle v h k+reach v k^2*k-reach v h^2*h)/2
def m₁ (v h k : ℝ) := (reach v k^2-reach v h^2)/2
def m₂ (v h k : ℝ) := v^2*(angle v h k-m₀ v h k)
def sag (v h k : ℝ) := ((h-k)*reach v k^2-angle v h k)/2
def gap (v h k : ℝ) := sag v h k/h

lemma reach_pos (hv : 0<v) (h : ℝ) : 0<reach v h := by unfold reach;positivity
lemma reach_sq (hv : 0<v) (h : ℝ) : reach v h^2=1/(1/v^2+h^2) := by
  rw [reach,div_pow,sq_sqrt (by positivity)]
  field_simp
lemma reach_eq (hv : 0<v) (ht : 0< t) (he : 1/v^2+h^2=1/t^2) :
    reach v h=t := by
  apply (sq_eq_sq₀ (reach_pos hv _).le ht.le).mp
  rw [reach_sq hv,he,one_div_one_div]
lemma reach_le (hv : 0<v) (h : ℝ) : reach v h≤v := by
  apply div_le_self hv.le
  rw [one_le_sqrt]
  exact le_add_of_nonneg_right (sq_nonneg _)
lemma reach_lt (hv : 0<v) (hh : 0<h) : reach v h<v := by
  refine div_lt_self hv ?_
  rw [lt_sqrt (by norm_num),one_pow]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (mul_pos hv hh))
lemma reach_decreasing (hv : 0<v) (hk : 0≤k) (he : k<h) :
    reach v h<reach v k := by
  apply div_lt_div_of_pos_left hv (by positivity : 0<√(1+(v*k)^2))
  apply sqrt_lt_sqrt (by positivity)
  exact add_lt_add_right (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left he hv) (mul_nonneg hv.le hk)
    (by decide : (2:ℕ)≠0)) _
lemma reach_anti (hv : 0<v) (hk : 0≤k) (he : k≤h) : reach v h≤reach v k := by
  rcases he.eq_or_lt with e|e
  · rw [e]
  exact (reach_decreasing hv hk e).le

lemma cap_sq (ht : t∈Icc (0:ℝ) v) : cap v t^2=1-(t/v)^2 := by
  rcases ht with ⟨hn,hu⟩
  by_cases hv : v=0
  · simp [cap,hv]
  have he : 0<v := lt_of_le_of_ne (hn.trans hu) (Ne.symm hv)
  exact sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (div_nonneg hn he.le) ((div_le_one he).mpr hu)))
lemma cap_pos (ht : t∈Ico (0:ℝ) v) : 0<cap v t := by
  have hv := ht.1.trans_lt ht.2
  have h := lt_of_le_of_lt (show 0≤ t from ht.1) ht.2
  exact sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ (div_nonneg ht.1 hv.le)
    ((div_lt_one h).mpr ht.2) (by decide)))
lemma cap_reach (hv : 0<v) (hh : 0≤h) : cap v (reach v h)=reach v h*h := by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (reach_pos hv h).le hh)).mp
  change cap v (reach v h)^2=_
  rw [cap_sq ⟨(reach_pos hv h).le,reach_le hv h⟩,div_pow,mul_pow,reach_sq hv]
  field_simp
  ring
lemma sag_eq (v h k : ℝ) : sag v h k=h*m₁ v h k-m₀ v h k := by rw [sag,m₁,m₀];ring

end PL01.Family.TwoQuery.Pattern
