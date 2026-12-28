import Papers.AsterDuo
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def inc (I : Lens) := I.c*((∑ i,I.Z i)*m₁ I.v I.h I.k-m₀ I.v I.h I.k)
lemma Lens.Ready.work {I : Lens} (H : I.Ready) :
    (∑ i,I.budget i)=2*I.duration+2*inc I := by
  simp only [Lens.budget,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,H.sum]
  have hv := H.arc.pos
  rw [inc,Lens.duration,m₂]
  field_simp
  ring

lemma Duo.cost_eq {I J : Lens} (M : Duo I J U) (ha : 0<a) :
    (M.roll.law ha).K*J.hi^2=I.duration+J.duration+2*(inc I+inc J) := by
  rw [M.roll.cost_eq,div_mul_cancel₀ _ (pow_ne_zero 2 M.last.hi_pos.ne'),fee,M.duration]
  simp only [M.energy_val,Finset.sum_add_distrib,M.first.work,M.last.work]
  ring

lemma Duo.before_eq {I J : Lens} (M : Duo I J U) (ha : 0<a) (i : Fin 3) :
    ((M.roll.law ha).U i-(M.roll.law ha).before i)*J.hi^2=I.budget i+J.budget i := by
  rw [M.roll.energy_eq,M.energy_val,div_mul_cancel₀ _ (pow_ne_zero 2 M.last.hi_pos.ne')]

end PL01.Family.TwoQuery.Pattern
