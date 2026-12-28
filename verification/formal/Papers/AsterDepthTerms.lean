import Papers.AsterWestPay
import Papers.AsterEastPay
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma pair_depthA (hz : 0<z) (x y k ρ s u γ : ℝ) :
    (pairA x y z k ρ s u γ).budget 2/2-z^2*(pairA x y z k ρ s u γ).mat 2 2=(u*γ*s/z)*(z*sag ρ (1/z) s) := by
  simp [Lens.budget,Lens.mat,form,pairA,sag_eq]
  field_simp
lemma tail_depthA (hz : 0<z) (hl : 0<L) (x y k s α u γ : ℝ) :
    (tailA x y z k s L α u γ).budget 2/2-z^2*(tailA x y z k s L α u γ).mat 2 2=(u*γ*s/z)*((1-z*s)*m₁ 1 L α+z*s*gap 1 L α) := by
  simp [Lens.budget,Lens.mat,form,tailA,gap,sag_eq]
  field_simp
  ring
lemma pair_depthB (hz : 0<z) (x b o w τ t u γ : ℝ) :
    (pairB x b z o w τ t u γ).budget 2/2-z^2*(pairB x b z o w τ t u γ).mat 2 2=0 := by
  simp [Lens.budget,Lens.mat,form,pairB]
  field_simp
  ring
lemma tail_depthB (hz : 0<z) (hl : 0<l) (x b o t β u γ : ℝ) :
    (tailB x b z o t l β u γ).budget 2/2-z^2*(tailB x b z o t l β u γ).mat 2 2=u*(γ/z^2)*gap b l β := by
  simp [Lens.budget,Lens.mat,form,tailB,gap,sag_eq]
  field_simp

namespace WestLaw
variable (N : WestLaw x y z k V ρ s L α R u γ)
include N

lemma second (ha : 0<a) :
    ((N.law ha).U 2-(N.law ha).before 2)*R^2=(pairA x y z k ρ s u γ).budget 2+(tailA x y z k s L α u γ).budget 2 := by
  have h := N.duo.before_eq ha 2
  change ((N.law ha).U 2-(N.law ha).before 2)*(tailA x y z k s L α u γ).hi^2=_ at h
  rwa [N.last_radius,head_budget] at h
end WestLaw
namespace EastLaw
variable (N : EastLaw x y z k V b o w τ t l β r u γ e)
include N

lemma second_moment (ha : 0<a) :
    ((N.law ha).U 2-(N.law ha).before 2)*r^2=(pairB x b z o w τ t u γ).budget 2+(tailB x b z o t l β u γ).budget 2 := by
  have h := N.duo.before_eq ha 2
  rw [N.duo.roll.energy_eq,N.startA,N.finishB] at h
  rw [law,N.roll.energy_eq]
  exact h
end EastLaw

end PL01.Family.TwoQuery.Pattern
