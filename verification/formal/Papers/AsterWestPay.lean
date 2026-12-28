import Papers.AsterInc
import Papers.AsterAlphaLaw
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma head_inc (x y z k ρ s L u γ : ℝ) :
    inc (headA x y z k ρ s L u γ)=inc (pairA x y z k ρ s u γ) := by
  rw [headA]
  split
  next hs => simp [inc,tailA,pairA,same_m₀,hs]
  rfl
lemma pair_incA (hz : 0<z) (x y k ρ s u γ : ℝ) :
    inc (pairA x y z k ρ s u γ)=(u*γ*s/z)*(z*sag ρ (1/z) s) := by
  simp only [inc,Fin.sum_univ_three,sag_eq]
  change u*γ*s*((0+0+1/z)*m₁ ρ (1/z) s-m₀ ρ (1/z) s)=_
  field_simp
  ring

lemma tail_incA (hz : 0<z) (hl : 0<L) (he : L^2=k^2+s^2)
    (x y u γ : ℝ) {α : ℝ} (h : x+y*k=1) (hy : 0<y) (hw : γ=y/k) (hk : 0<k) :
    inc (tailA x y z k s L α u γ)=u*f₀ x L α+(u*γ*s/z)*((1-z*s)*m₁ 1 L α+z*s*gap 1 L α) := by
  rw [inc,Fin.sum_univ_three]
  change u*γ*L*((-x*k/(y*L)+k/(y*L)+s/(z*L))*m₁ 1 L α-m₀ 1 L α)=_
  have h₀ : -x*k/(y*L)+k/(y*L)+s/(z*L)=(k^2+s/z)/L := by
    field_simp
    linear_combination (norm:=ring) -k*z*h
  rw [h₀,f₀,show 1-x=y*k by linarith,hw,gap,sag_eq]
  field_simp
  linear_combination (norm:=ring) -(u*z*m₀ 1 L α)*he
namespace WestLaw
variable (N : WestLaw x y z k V ρ s L α R u γ)
include N

lemma pay (ha : 0<a) :
    (N.law ha).K*R^2=(pairA x y z k ρ s u γ).duration+(tailA x y z k s L α u γ).duration+2*(u*f₀ x L α+(u*γ*s/z)*f₂ z ρ s L α) := by
  have h := N.duo.cost_eq ha
  change (N.law ha).K*(tailA x y z k s L α u γ).hi^2=_ at h
  rw [N.last_radius,head_duration,head_inc,pair_incA N.height,
    tail_incA N.height N.span N.length x y u γ N.cent N.pos N.weight N.steep] at h
  rw [h,f₂]
  ring
end WestLaw

end PL01.Family.TwoQuery.Pattern
