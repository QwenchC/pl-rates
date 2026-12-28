import Papers.AsterAlphaEnd
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma same_m₀ (v h : ℝ) : m₀ v h h=0 := by unfold m₀ angle;ring
lemma same_m₂ (v h : ℝ) : m₂ v h h=0 := by simp [m₂,same_m₀,angle]
lemma head_mat (x y z k ρ s L u γ : ℝ) (i j : Fin 3) :
    (headA x y z k ρ s L u γ).mat i j=(pairA x y z k ρ s u γ).mat i j := by
  rw [headA]
  split
  next hs => simp [Lens.mat,tailA,pairA,form,same_m₀,same_m₂,hs]
  rfl
lemma head_budget (x y z k ρ s L u γ : ℝ) (i : Fin 3) :
    (headA x y z k ρ s L u γ).budget i=(pairA x y z k ρ s u γ).budget i := by
  rw [headA]
  split
  next hs => simp [Lens.budget,tailA,pairA,same_m₂,hs]
  rfl
lemma head_duration (x y z k ρ s L u γ : ℝ) :
    (headA x y z k ρ s L u γ).duration=(pairA x y z k ρ s u γ).duration := by
  rw [headA]
  split
  next hs => simp [Lens.duration,tailA,pairA,hs,angle]
  rfl
namespace WestLaw
variable (N : WestLaw x y z k V ρ s L α R u γ)
include N

omit N in
def law (N : WestLaw x y z k V ρ s L α R u γ) (ha : 0<a) : Law a := N.duo.roll.law ha
lemma mass (ha : 0<a) (i : Fin 3) : (N.law ha).U i=(endA x z s L α u γ) i := N.duo.roll.U_eq ha i
lemma one (ha : 0<a) : (N.law ha).U 1=u := N.mass ha 1
lemma two (ha : 0<a) : (N.law ha).U 2=u*γ*s/z := N.mass ha 2
lemma L_eq (ha : 0<a) (i j : Fin 3) :
    (N.law ha).L i j=((pairA x y z k ρ s u γ).mat i j+(tailA x y z k s L α u γ).mat i j)/(2*a) := by
  rw [law,N.duo.mat ha i j,head_mat]
lemma K_pre (ha : 0<a) :
    (N.law ha).K=u*(γ*L/α-x)+u+u*γ*s/z-u*γ*L/(R^2*α) := by
  rw [law,N.duo.cost,show (tailA x y z k s L α u γ).k=α from rfl,N.end_match,N.last_radius,Fin.sum_univ_three]
  rfl
lemma K_eq (ha : 0<a) :
    (N.law ha).K=u*(1-x+γ*s/z-γ*L*α) := by
  have ht := N.last
  have hr : 1/R^2=1+α^2 := by rw [N.finish,reach_sq one_pos,one_div_one_div];norm_num
  rw [N.K_pre ha,show u*γ*L/(R^2*α)=(u*γ*L/α)*(1/R^2) by ring,hr]
  field_simp
  ring
lemma K_shape (ha : 0<a) :
    (N.law ha).K=u*γ*(k^2+s/z-L*α) := by
  rw [N.K_eq,show 1-x=γ*k^2 by
    rw [N.weight,show y/k*k^2=y*k by have h := N.steep;field_simp]
    linarith [N.cent]]
  ring
lemma total_eq (ha : 0<a) :
    (N.law ha).U 1+(N.law ha).U 2-u*x-(N.law ha).K=u*γ*L*α := by
  rw [N.one,N.two,N.K_eq];ring
end WestLaw

end PL01.Family.TwoQuery.Pattern
