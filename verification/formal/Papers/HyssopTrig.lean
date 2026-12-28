import Family.Digits
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Seventh
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {z v h : ℝ}

/-- Paper II §12, the example with p=1/7 and lower curvature −1. -/
def P : Param := ⟨1/6,1/2,by norm_num,le_rfl,by norm_num⟩
lemma valid : Interior (1/7) (-1) := by constructor <;> norm_num
lemma shape : param valid=P := by unfold param P;congr 1 <;> norm_num
lemma curvature : P.b=4 := by norm_num [Param.b,Param.A,P]
lemma index : P.K=2 := by rw [Param.K,curvature];norm_num
lemma m : P.m=1/2 := rfl
lemma n : P.n=1/2 := by norm_num [P,Param.n]
lemma a : P.a=1/6 := rfl
lemma circle (v : ℝ) : ratio P 0 v^2=4/(4+v^2) := by rw [ratio_sq,curvature];ring

lemma trig (v : ℝ) :
    sin (angle P 0 v)=v*ratio P 0 v^2 ∧
    cos (angle P 0 v)=2*ratio P 0 v^2-1 := by
  rw [angle,index,arctan_zero,zero_div,arctan_zero,sub_zero,zero_add,Real.sin_two_mul,
    Real.cos_two_mul,Real.sin_arctan,Real.cos_arctan,circle]
  constructor <;> field_simp <;> rw [Real.sq_sqrt (by positivity : 0≤((2:ℝ)^2+v^2)/2^2)] <;> ring

lemma low (hv : 0<v) : lowK P v=1/ratio P 0 v := by
  have hr := ratio_pos P 0 v
  rw [lowK_eq P hv,(trig v).1];field_simp

lemma next (hv : 0<v) : lowR P v=2*(lowK P v+2/lowK P v)/7 := by
  have hr := ratio_pos P 0 v
  rw [lowR,lowP,ite_eq_right (by rw [m];norm_num : P.m≠0),low hv,(trig v).2,m,a]
  field_simp
  ring

lemma zero_radius : Family.root P 0^2=2 := by
  let r := Family.root P 0
  have hv : 0<r := root_pos P le_rfl
  have he : angle P 0 r=arctan (2*r) := by
    unfold r
    rw [root_angle P le_rfl,tau,target,n];ring_nf
  have hi : sin (angle P 0 r)=2*r*cos (angle P 0 r) := by
    rw [he,sin_arctan,cos_arctan];ring
  rw [(trig r).1,(trig r).2,circle] at hi
  field_simp at hi
  change r^2=2
  linarith

end PL01.Family.Seventh
