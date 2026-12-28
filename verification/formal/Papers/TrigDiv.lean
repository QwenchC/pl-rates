import Papers.TrigRange
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

lemma W_hi (hx : 0<x) : W x≤hiW (x^2) := by
  rw [W,S,div_le_iff₀ (pow_pos hx _),sub_le_comm,le_div_iff₀ (by positivity)]
  apply le_trans _ (sin_odd (n:=5) (by norm_num) (by positivity))
  norm_num [hiW,ts,term,Nat.factorial]
  exact le_of_eq (by ring)
lemma W_lo (hx : 0<x) : loW (x^2)≤W x := by
  rw [W,S,le_div_iff₀ (pow_pos hx _),le_sub_comm,div_le_iff₀ (by positivity)]
  apply le_trans (sin_even (n:=6) (by norm_num) (by positivity))
  norm_num [loW,ts,term,Nat.factorial]
  exact le_of_eq (by ring)

def sixth (x : ℝ) := loS (x^2)+x^12/6227020800
lemma ts6 (hx : 0<x) : ts 6 x/x=sixth x := by
  rw [div_eq_iff hx.ne']
  norm_num [sixth,loS,ts,term,Nat.factorial]
  ring

set_option maxHeartbeats 1400000 in
lemma diff_sixth (x t : ℝ) :
    sixth (x*(1-2*t))-sixth x=loD (x^2) t*(x^2*t) := by
  unfold sixth loD loS
  ring

lemma D_lo (hx : 0<x) (ht : 0<t) (hu : t<1/2) : loD (x^2) t ≤ D x t := by
  have hT : 0<1-2*t := by linarith only [hu]
  have hy := mul_pos hx hT
  have hm := sinc_incr hy (mul_le_of_le_one_right hx.le (by linarith only [ht]))
  rw [sub_div,sub_div,ts6 hy,ts6 hx] at hm
  rw [D,S,S,le_div_iff₀ (by positivity),← diff_sixth]
  linarith only [hm]

end PL01.Family.Relative.Threshold
