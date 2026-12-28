import Papers.AsterLaw
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}

lemma weight_sq (M : Weight) : M.total-(∫ t,t^2 ∂M.μ)=
    ∫ t,M.density t*(2*t) ∂timeMeasure := by
  have h : AbsolutelyContinuousOnInterval (fun x : ℝ => x^2) 0 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hd : deriv (fun x : ℝ => x^2)=(fun t => 2*t) := by
    funext t
    simp
  simpa only [hd,one_pow,mul_one] using (M.parts h).2.2.symm

def fee (s r : ℝ) (W : ℝ → Vec) (Ω : ℝ → ℝ) :=
  (∑ i,area s r (energy W i))-area s r Ω
def loadAt (W : ℝ → Vec) (Ω : ℝ → ℝ) (x : ℝ) :=
  x^2*(∑ i,W x i)-x*Ω x

namespace Roll
variable (F : Roll s r U W Ω)
include F

lemma energy_eq (ha : 0<a) (i : Fin 3) :
    (F.law ha).U i-(F.law ha).before i=area s r (energy W i)/r^2 := by
  rw [Gauge.U,Gauge.before,weight_sq,area,← intervalIntegral.integral_div]
  refine (pull F.pos ⟨F.start,F.sorted⟩ ((F.work i).div_const (r^2)) ?_ ?_).2
  · intro t ht
    rw [show ((F.law ha).law i).density t=0 from (F.ramp i).empty ht.2,zero_mul]
  intro t ht
  have hr := F.pos
  rw [show ((F.law ha).law i).density t=W (r*t) i from F.value i ht,energy]
  field_simp
lemma cost_eq (ha : 0<a) :
    (F.law ha).K=fee s r W Ω/r^2 := by
  rw [Gauge.K,fee,sub_div,Finset.sum_div]
  simp_rw [F.energy_eq ha]
  congr 1
  unfold area
  rw [← intervalIntegral.integral_div]
  exact F.velocity_time.2
lemma coefficient_eq (ha : 0<a) (i : Fin 3) (ht : t∈Ioc (s/r) 1) :
    (F.law ha).coefficient i t=r*(step W Ω i (r*t)/a) := by
  have hr := F.pos
  rw [Gauge.coefficient,F.W_eq ha i ht,F.omega_eq ha ht,step]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring
lemma psi_eq (ha : 0<a) (i : Fin 3) (ht : t∈Icc (s/r) 1) :
    (F.law ha).ψ t i=area (r*t) r (step W Ω i)/a := by
  rw [Gauge.ψ,setIntegral_congr_fun measurableSet_Ioc (show EqOn _ (fun u =>
    r*(step W Ω i (r*u)/a)) (Ioc t 1) from fun _ hu =>
      F.coefficient_eq ha i ⟨ht.1.trans_lt hu.1,hu.2⟩),
    ← intervalIntegral.integral_of_le ht.2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_left _ F.pos.ne',
    smul_eq_mul,mul_one,← mul_div_assoc,mul_inv_cancel_left₀ F.pos.ne',area]
end Roll

end PL01.Family.TwoQuery.Pattern
