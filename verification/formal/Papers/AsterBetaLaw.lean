import Papers.AsterBetaEnd
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}
namespace EastLaw
variable (N : EastLaw x y z k V b o w τ t l β r u γ e)
include N

lemma roll : Roll V r (endB x b z o t l β u γ e) (chain (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ)) (combined (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ)) := by
  rw [← N.startA,← N.finishB]
  exact N.duo.roll
omit N in
def law (N : EastLaw x y z k V b o w τ t l β r u γ e) (ha : 0<a) : Law a :=
  N.roll.law ha
lemma U_eq (ha : 0<a) (i : Fin 3) : (N.law ha).U i=(endB x b z o t l β u γ e) i := N.roll.U_eq _ _
lemma first_mass (ha : 0<a) : (N.law ha).U 0=u*x := N.U_eq ha 0
lemma last_mass (ha : 0<a) : (N.law ha).U 2=u*(γ/z^2+e) := N.U_eq ha 2
lemma L_eq (ha : 0<a) (i j : Fin 3) :
    (N.law ha).L i j=((pairB x b z o w τ t u γ).mat i j+(tailB x b z o t l β u γ).mat i j)/(2*a) := by
  rw [law,N.roll.L_eq,← N.startA,← N.finishB]
  exact (N.duo.roll.L_eq ha i j).symm.trans (N.duo.mat ha i j)
lemma K_pre (ha : 0<a) :
    (N.law ha).K=u*x+u*γ*(l/β-x*t/o)/b^2+u*(γ/z^2)-u*γ*l/(r^2*β) := by
  have he := N.duo.cost ha
  rw [N.duo.roll.cost_eq,Fin.sum_univ_three,show (tailB x b z o t l β u γ).k=β from rfl,N.before₀,N.before₁,N.before₂,N.startA,N.finishB] at he
  rw [law,N.roll.cost_eq]
  exact he
lemma K_eq (ha : 0<a) :
    (N.law ha).K=u*γ*(t*τ+1/z^2-l*β) := by
  have hb := N.side
  have ho := N.front
  have hβ := N.last
  have hr : 1/r^2=1/b^2+β^2 := by rw [N.finish,reach_sq hb,one_div_one_div]
  have hm : γ*t/o=x := by rw [N.mass,mul_div_cancel_right₀ _ ho.ne']
  have hh : x-γ*x*t/o/b^2=γ*t*τ := by
    rw [show γ*x*t/o/b^2=x*(γ*t/o)/b^2 by ring,hm,N.mass]
    linear_combination (norm:=ring) -(x*N.angle)
  rw [N.K_pre ha,show u*γ*l/(r^2*β)=(u*γ*l/β)*(1/r^2) by ring,hr]
  field_simp
  field_simp at hh
  linear_combination (norm:=ring) u*β*hh
lemma total_eq (ha : 0<a) :
    u+(N.law ha).K=(N.law ha).U 0+(N.law ha).U 2 := by
  rw [N.first_mass,N.last_mass,N.K_eq,N.level]
  have hz : 1+γ*t*τ=x+o^2 := by
    rw [N.mass]
    linear_combination (norm:=ring) x*N.angle - N.norm
  linear_combination (norm:=ring) u*hz

lemma initial_atom (ha : 0<a) (i : Fin 3) : 0<Coin.atom (N.law ha) i (V/r) := by
  have hr := N.roll.pos
  have h := (N.roll.ramp i).jump ((div_lt_one hr).mpr N.open_time)
  have hv : chain (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ) V=(pairB x b z o w τ t u γ).along τ := by rw [← N.startA];exact N.duo.start
  rw [mul_div_cancel₀ _ hr.ne',hv] at h
  exact (N.start_pos i).trans_eq h.symm
end EastLaw

end PL01.Family.TwoQuery.Pattern
