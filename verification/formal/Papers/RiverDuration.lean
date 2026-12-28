import Papers.RiverCompare
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
open PL01.Family.TwoQuery.Dual
open Interp Planar
variable {a b c d e f h k l m p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {P T : Law a} {g : Data Space} {i : Fin 3}
variable {X Y : Fit}

lemma Roll.time_price {U : Vec} {W : ℝ → Vec} {Ω : ℝ → ℝ}
    (F : Roll s r U W Ω) (ha : 0<a) :
    volumeRate (F.law ha)*r^2=area s r Ω := by
  have he : volumeRate (F.law ha)=∫ x in s..r,Ω x/r^2 := F.velocity_time.2
  rw [he,intervalIntegral.integral_div,div_mul_cancel₀ _ (pow_ne_zero _ F.pos.ne')]
  rfl

lemma Duo.time_price {U : Vec} {I J : Lens} (M : Duo I J U) (ha : 0<a) :
    volumeRate (M.roll.law ha)*J.hi^2=I.duration+J.duration := by
  rw [M.roll.time_price,M.duration]

lemma WestLaw.volume {L : ℝ} (N : WestLaw x y z k V ρ s L α R u γ) (ha : 0<a) :
    volumeRate (N.law ha)*R^2=
      (pairA x y z k ρ s u γ).duration+(tailA x y z k s L α u γ).duration := by
  have h := N.duo.time_price ha
  change volumeRate (N.law ha)*(tailA x y z k s L α u γ).hi^2=_ at h
  rwa [N.last_radius,head_duration] at h
lemma EastLaw.volume {o : ℝ} (N : EastLaw x y z k V b o w τ t l β r u γ e) (ha : 0<a) :
    volumeRate (N.law ha)*r^2=
      (pairB x b z o w τ t u γ).duration+(tailB x b z o t l β u γ).duration := by
  have h := N.duo.duration
  rw [N.startA,N.finishB] at h
  rw [EastLaw.law,N.roll.time_price]
  exact h
namespace Fit
variable (X : Fit)
lemma timeP : volumeRate X.P*X.R^2=X.dur₀ := by
  by_cases h : X.g=0
  · rw [X.P_atom h]
    have hh := (atom_roll X.gain).time_price X.pos
    simp [area] at hh
    rw [atomLaw,hh]
    simp [dur₀,Lens.duration,A,N,pairA,tailA,h]
  rw [X.P_active h]
  exact (X.active h).volume X.pos
lemma timeT : volumeRate X.T*X.r^2=X.dur₁ := X.next.volume X.pos
lemma volume_sum : X.offsetBill X=(X.dur₀+X.dur₁)/(2*X.a) := by
  rw [offsetBill,Planar.cost,Planar.cost,← X.timeP,← X.timeT]
  ring
end Fit

end PL01.Family.TwoQuery.Pattern
