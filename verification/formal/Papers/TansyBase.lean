import Papers.TansyRescaled
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p s t w x y : ℝ} {F : ℝ → Chart}
namespace Upper.Start
open Data

def Z := atE path 0
lemma tested : Z.Base := (regular (s:=0) ⟨by norm_num,by norm_num⟩).base
lemma e : Z.e=0 := rfl
lemma cpos : 0<Z.c := by rw [c,arctan_one];positivity
lemma B : 0<Z.B := tested.B
lemma zpos : 0<Z.Z := tested.Z
lemma K : 0<Z.K := tested.K
lemma p_eq : Z.p=1 := by rw [Data.p,e];norm_num
lemma x_eq : Z.x=0 := by rw [Data.x,e];ring
lemma o_eq : Z.o=1 := by simp [Data.o,e]
lemma y_eq : Z.y=Z.B := by rw [Data.y,o_eq,mul_one]
lemma k_eq : Z.k=1/Z.B := by rw [Data.k,x_eq,y_eq,sub_zero]
lemma tau_eq : Z.tau=1 := by simp [Data.tau,e,o_eq]
lemma t_eq : Z.T=Z.X*Z.K/Z.Z := by simp [Z.expose_T,Data.namedT,e]
lemma r_eq : Z.r2=Z.B^2 := by simp [Data.r2,e,sq]
lemma R_eq : Z.R2=1 := by simp [Data.R2,e]
lemma v_eq : Z.v2=Z.Z^2 := by simp [Data.v2,e,sq]

lemma L0_eq : Z.L0=1/Z.B := by
  rw [Data.L0,e,k_eq]
  simp only [zero_mul,add_zero]
  rw [← sq]
  exact Real.sqrt_sq (one_div_pos.mpr B).le
lemma L1_eq : Z.L1=1/Z.Z := by
  rw [Data.L1,e]
  simp only [zero_mul,add_zero]
  rw [← sq]
  rw [← one_div_pow,Real.sqrt_sq (one_div_pos.mpr zpos).le]
lemma W0_eq : Z.W0=Z.B := by
  rw [Data.W0,e,k_eq]
  simp only [zero_mul,zero_add]
  rw [← sq]
  rw [Real.sqrt_sq (one_div_pos.mpr B).le,one_div_one_div]
lemma P0_eq : Z.P0=Z.B^2 := by simp [Data.P0,e,L0_eq,sq]
lemma P1_eq : Z.P1=Z.Z^2 := by simp [Data.P1,e,L1_eq,sq]
end Upper.Start

end PL01.Family.TwoQuery.Slate
