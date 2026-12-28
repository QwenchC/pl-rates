import Papers.AsterImage
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def move (x y z : ℝ) (I : Lens) := realize x y z I.displacement
lemma move_eq (x y z : ℝ) (I : Lens) :
    move x y z I=m₁ I.v I.h I.k • realize x y z I.D+m₀ I.v I.h I.k • realize x y z I.Z := by
  have h : I.displacement=(fun i => m₁ I.v I.h I.k*I.D i+m₀ I.v I.h I.k*I.Z i) := by
    ext i;rw [Lens.displacement,totalStep,mul_comm (I.D i),mul_comm (I.Z i)]
  rw [move,h,realize_lin]
lemma Lens.travel (I : Lens) (he : Sector I.v I.h I.k)
    (x y z : ℝ) (G : Space) :
    ⟪G,move x y z I⟫=(I.hi^2-I.lo^2)/2-loss (image x y z I) G I.lo I.hi := by
  have hc : Continuous (fun t => ⟪G,image x y z I t⟫) :=
    continuous_const.inner (turn_cont _ _ _)
  rw [loss,intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),integral_id,sub_sub_cancel,move_eq,inner_add_right,
    real_inner_smul_right,real_inner_smul_right]
  have h : (fun t => ⟪G,image x y z I t⟫)=
      fun t => t*⟪G,realize x y z I.D⟫+cap I.v t*⟪G,realize x y z I.Z⟫ := by
    funext t;rw [image,turn_dot]
  rw [h,Lens.lo,Lens.hi,intervalIntegral.integral_add
    ((continuous_id'.intervalIntegrable _ _).mul_const _)
    (((cap_cont _).intervalIntegrable _ _).mul_const _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,he.area_eq,
    Sector.first_eq]

lemma loss_congr {Y Y' : ℝ → Space} (h : s≤r) (he : EqOn Y Y' (Icc s r)) (G : Space) :
    loss Y G s r=loss Y' G s r := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  intro u hu
  simp only [he hu]

lemma join_motion {I J : Lens} {Y : ℝ → Space}
    (hI : Sector I.v I.h I.k) (hJ : Sector J.v J.h J.k)
    (hi : I.lo=s) (hj : J.hi=r) (he : I.hi=J.lo)
    (hc : Continuous Y) (h₁ : EqOn (image x y z I) Y (Icc I.lo I.hi))
    (h₂ : EqOn (image x y z J) Y (Icc J.lo J.hi)) (G : Space) :
    ⟪G,move x y z I+move x y z J⟫=(r^2-s^2)/2-loss Y G s r := by
  rw [inner_add_right,I.travel hI,J.travel hJ,loss_congr (show I.lo≤I.hi from hI.sorted) h₁,
    loss_congr (show J.lo≤J.hi from hJ.sorted) h₂,hi,hj,he]
  linarith [loss_add hc G s J.lo r]

end PL01.Family.TwoQuery.Pattern
