import Papers.AsterAlphaHeld
import Papers.AsterBetaHeld
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma held.bounds (h : held P r i s b) (hs : 0≤ s) :
    P.U i*s^2≤P.before i*r^2 ∧ P.before i*r^2≤P.U i*b^2 := by
  have hl : (∫ _t,s^2 ∂(P.law i).μ)≤∫ t,t^2*r^2 ∂(P.law i).μ := by
    refine integral_mono_ae (integrable_const _) ((P.second i).mul_const _) ?_
    filter_upwards [h] with t ht
    rw [← mul_pow,mul_comm t]
    exact pow_le_pow_left₀ hs ht.1 _
  have hu : (∫ t,t^2*r^2 ∂(P.law i).μ)≤∫ _t,b^2 ∂(P.law i).μ := by
    refine integral_mono_ae ((P.second i).mul_const _) (integrable_const _) ?_
    filter_upwards [h] with t ht
    rw [← mul_pow,mul_comm t]
    exact pow_le_pow_left₀ (hs.trans ht.1) ht.2 _
  rw [integral_const,smul_eq_mul,integral_mul_const] at hl hu
  exact ⟨hl,hu⟩
namespace EastLaw
variable (N : EastLaw x y z k V b o w τ t l β r u γ e)
include N

lemma short : w<z := by
  have hw := N.width
  have hz := N.height
  by_contra! he
  have h := one_div_le_one_div_of_le (sq_pos_of_pos hz) (pow_le_pow_left₀ hz.le he 2)
  linarith [N.w_sq,one_div_pos.mpr (sq_pos_of_pos N.side)]
lemma two_range (ha : 0<a) : held (N.law ha) r 2 V w :=
  (N.held₂ ha).mono le_rfl (reach_le N.width _)
end EastLaw

end PL01.Family.TwoQuery.Pattern
