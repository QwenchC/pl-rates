import Papers.AsterInc
import Papers.AsterBetaLaw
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

lemma pair_inc : inc (pairB x b z o w τ t u γ)=u*x*o*sag w τ t := by
  rw [inc,N.clean]
  change u*γ*t*(τ*m₁ w τ t-m₀ w τ t)=_
  rw [mul_assoc u γ t,N.mass,sag_eq]
  ring
lemma right_zero : e*gap b l β=0 := by
  rcases N.face with h|h
  · rw [h,zero_mul]
  rw [h,gap_same,mul_zero]
lemma tail_z : ∑ i,(tailB x b z o t l β u γ).Z i=(t*τ+1/z^2)/l := by
  rw [Fin.sum_univ_three]
  change t/(o*l)+ -x*t/(b^2*o*l)+1/(z^2*l)=(t*τ+1/z^2)/l
  have he : 1/o+-x/(b^2*o)=τ := by simpa [pairB,Fin.sum_univ_three] using N.clean
  rw [← he]
  ring
lemma tail_inc : inc (tailB x b z o t l β u γ)=u*x*o*((τ-t)*m₁ b l β+t*gap b l β)+
    u*(γ/z^2+e)*gap b l β := by
  rw [inc,N.tail_z]
  change u*γ*l*((t*τ+1/z^2)/l*m₁ b l β-m₀ b l β)=_
  have hl := N.span
  have h : u*(γ/z^2+e)*gap b l β=u*γ/z^2*gap b l β := by
    linear_combination (norm:=ring) u*N.right_zero
  rw [h,mul_assoc u x o,← N.mass,show u*γ/z^2=u*γ*(1/z^2) by ring,
    show 1/z^2=l^2-t^2 by linarith [N.length],gap,sag_eq]
  field_simp
  ring

lemma pay (ha : 0<a) :
    (N.law ha).K*r^2=(pairB x b z o w τ t u γ).duration+(tailB x b z o t l β u γ).duration+2*(u*x*j₀ o w τ t b l β+
      u*(γ/z^2+e)*j₂ b l β) := by
  have h := N.duo.cost_eq ha
  rw [N.duo.roll.cost_eq,N.startA,N.finishB,N.pair_inc,N.tail_inc] at h
  rw [law,N.roll.cost_eq,h,j₂,j₀]
  ring
end EastLaw

end PL01.Family.TwoQuery.Pattern
