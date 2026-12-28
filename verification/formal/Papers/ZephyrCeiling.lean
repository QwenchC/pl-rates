import Papers.ZephyrIndicator
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

namespace Limit
open PL01.Family.TwoQuery.Profile
def update (w v : ℝ) := c₀+(w*v)^3/3
def high (w : ℝ) := update w (update w (update w 1))

lemma error_bound (hz : 0≤x) : Profile.error x≤x^3/3 := by
  apply sub_nonneg.mp
  apply nonneg_of_diff (f:=fun t => t^3/3-Profile.error t)
    (g:=fun t => t^4/(1+t^2)) hz _ (fun _ => by positivity) (by simp [Profile.error])
  intro t
  convert! (((hasDerivAt_id' t).pow 3).div_const 3).sub (derror t) using 1
  norm_num
  field_simp
  ring

lemma first (ht : t∈Ioc (0:ℝ) (1/2)) : zed t≤ t*1 := by
  have hm := monotone_of_deriv_nonneg (fun t => (derror t).differentiableAt)
    (fun t => by rw [(derror t).deriv]; positivity)
  have hf := Profile.fixed ht
  have hh := hm (show zed t≤1 by linarith [hf.2.2,ht.2])
  have he : c₀+Profile.error (1:ℝ)=1 := by rw [c₀,Profile.error,arctan_one];ring
  rw [← he]
  exact hf.1.le.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh _) ht.1.le)

lemma sharpen (ht : t∈Ioc (0:ℝ) (1/2)) (h : zed t≤ t*x) : zed t≤ t*update t x := by
  have hp := (mul_pos cp ht.1).le.trans (Profile.fixed ht).2.1
  exact (Profile.fixed ht).1.le.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ((error_bound hp).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hp h 3) (by norm_num))) _) ht.1.le)

lemma cap (ht : t∈Ioc (0:ℝ) (1/2)) : zed t≤ t*high t :=
  sharpen ht (sharpen ht (sharpen ht (first ht)))
end Limit

end PL01.Family.TwoQuery.Slate.Profit
