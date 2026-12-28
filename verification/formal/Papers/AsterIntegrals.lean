import Papers.AsterActive
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def form (v h k c : ℝ) (D Z : Vec) (i j : Fin 3) :=
  c*(D i*D j*m₂ v h k+(D i*Z j+Z i*D j)*m₁ v h k+Z i*Z j*m₀ v h k)
def totalStep (v h k : ℝ) (D Z : Vec) (i : Fin 3) :=
  D i*m₁ v h k+Z i*m₀ v h k

lemma step_arc (hc : 0<c) (hp : 0<cap v t) (D Z : Vec) (i : Fin 3) :
    step (stream v c D Z) (densityV v c) i t=D i*t+Z i*cap v t := by
  rw [step,stream,densityV]
  field_simp
lemma prod_arc (hc : 0<c) (hp : 0<cap v t) (D Z : Vec) (i j : Fin 3) :
    prod (stream v c D Z) (densityV v c) i j t=
      c*(D i*D j*(t^2/cap v t)+(D i*Z j+Z i*D j)*t+Z i*Z j*cap v t) := by
  rw [prod,stream,stream,densityV]
  field_simp
  ring

namespace Active
variable (H : Active v h k)
include H

lemma products (hc : 0<c) (D Z : Vec) (i j : Fin 3) :
    area (reach v h) (reach v k) (prod (stream v c D Z) (densityV v c) i j)=
    form v h k c D Z i j := by
  have eq : EqOn (prod (stream v c D Z) (densityV v c) i j)
      (fun t => c*(D i*D j*(t^2/Pattern.cap v t)+(D i*Z j+Z i*D j)*t+Z i*Z j*Pattern.cap v t))
      (uIcc (reach v h) (reach v k)) := by
    rw [uIcc_of_le H.sorted]
    exact fun _ ht => prod_arc hc (H.cap ht) D Z i j
  have hi := H.second_int.const_mul (D i*D j)
  have hj := (continuous_id'.intervalIntegrable (μ:=volume) (reach v h) (reach v k)).const_mul
    (D i*Z j+Z i*D j)
  rw [area,intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi.add hj) (((cap_cont v).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_add hi hj]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,H.second_eq,H.area_eq,Sector.first_eq,form]

lemma steps (hc : 0<c) (D Z : Vec) (i : Fin 3) :
    area (reach v h) (reach v k) (step (stream v c D Z) (densityV v c) i)=
    totalStep v h k D Z i := by
  have eq : EqOn (step (stream v c D Z) (densityV v c) i)
      (fun t => D i*t+Z i*Pattern.cap v t) (uIcc (reach v h) (reach v k)) := by
    rw [uIcc_of_le H.sorted]
    exact fun _ ht => step_arc hc (H.cap ht) D Z i
  rw [area,intervalIntegral.integral_congr eq,
    intervalIntegral.integral_add ((continuous_id'.intervalIntegrable _ _).const_mul _)
      (((cap_cont v).intervalIntegrable _ _).const_mul _)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,H.area_eq,Sector.first_eq,totalStep]
end Active

end PL01.Family.TwoQuery.Pattern
