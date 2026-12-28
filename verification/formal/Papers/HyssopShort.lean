import Papers.HyssopTrig
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Seventh
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {z v h : ℝ}

lemma first_boundary : 1+critical P 0=√6-1 := by
  let r := Family.root P 0
  have h₀ := critical_eq P 0
  rw [m,← lowK_end,low (root_pos P le_rfl)] at h₀
  have hb : (2/ratio P 0 r)^2=6 := by rw [div_pow,circle,zero_radius];norm_num
  have ht := ratio_pos P 0 r
  have hh : 2/ratio P 0 r=√6 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by rw [hb,Real.sq_sqrt (by norm_num)])
  unfold r at hh
  linear_combination (norm:=ring) 2*h₀ + hh

lemma inversion (hh : h∈Ioc 1 (√6-1)) :
    lowK P (lowSolve P (h-1))=(1+h)/2 ∧
    (1+h)/2=1/ratio P 0 (lowSolve P (h-1)) := by
  have he := lowSolve_spec P (sub_pos.mpr hh.1) (by linarith only [first_boundary,hh.2])
  have hy := he.2
  rw [lowD,ite_eq_right (by rw [m];norm_num : P.m≠0),m] at hy
  rw [← low he.1.1]
  constructor <;> linarith

theorem short_value (hh : h∈Ioc 1 (√6-1)) :
    Family.rate (1/7) (-1) h=(2*((1+h)/2+2/((1+h)/2))/7)^2 := by
  have hs := sub_pos.mpr hh.1
  have he := lowSolve_spec P hs (by linarith only [first_boundary,hh.2])
  have hm := factor_low P hs (by linarith only [first_boundary,hh.2])
  rw [add_sub_cancel] at hm
  rw [rate_interior valid (zero_lt_one.trans hh.1),shape,hm,next he.1.1,(inversion hh).1]

theorem four_thirds : Family.rate (1/7) (-1) (4/3)=14641/21609 := by
  have he : (4:ℝ)/3∈Ioc 1 (√6-1) := by
    have h := Real.sq_sqrt (show (0:ℝ)≤6 by norm_num)
    constructor
    · norm_num
    nlinarith [Real.sqrt_nonneg (6:ℝ)]
  rw [short_value he]
  norm_num

end PL01.Family.Seventh
