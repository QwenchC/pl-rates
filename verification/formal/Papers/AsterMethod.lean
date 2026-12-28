import Papers.AsterVisible
import Papers.AsterDepth
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual

universe u
variable {p a Q d β δ : ℝ} {P T : Law a}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem upper_of (C : Certificate P T Q d β δ) (hp : 0<p) (hp' : p<1)
    (ha : a=p/(1-p)) {F : Smooth E} (hF : Lift.convexPL p F) :
    F.f (Oracle.query F (policy d β δ) 2)≤Q*F.f 0 := by
  subst a
  exact C.upper hp hp' hF

theorem coin_of (C : Certificate P T Q d β δ) (R : Nonempty (Coin.Profile P T d))
    (hp : 0<p) (hp' : p<1) (ha : a=p/(1-p)) (hd : 0<d) :
    ∃ d₁ δ₁ d₂ δ₂ ε : ℝ,0<ε ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
      ∀ F : Smooth V,Lift.convexPL p F → 0<F.f 0 →
      (F.f (Oracle.query F (policy d₁ β δ₁) 2)+F.f (Oracle.query F (policy d₂ β δ₂) 2))/2 ≤
        (Q-ε)*F.f 0 := by
  subst a
  obtain ⟨H⟩ := R
  exact Coin.improvement C H hp hp' hd

namespace Fit.Stationary
variable {X : Fit} (H : X.Stationary)
include H

theorem upper (hp : 0<p) (hp' : p<1) (ha : X.a=p/(1-p)) {F : Smooth E}
    (hF : Lift.convexPL p F) :
    F.f (Oracle.query F (policy X.d X.out X.adj) 2)≤X.Q*F.f 0 :=
  upper_of H.certificate hp hp' ha hF

theorem coin (h : X.strictContact) (hp : 0<p) (hp' : p<1) (ha : X.a=p/(1-p)) :
    ∃ d₁ δ₁ d₂ δ₂ ε : ℝ,0<ε ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
      ∀ F : Smooth V,Lift.convexPL p F → 0<F.f 0 →
      (F.f (Oracle.query F (policy d₁ X.out δ₁) 2)+F.f (Oracle.query F (policy d₂ X.out δ₂) 2))/2 ≤
        (X.Q-ε)*F.f 0 :=
  coin_of H.certificate (X.profile h) hp hp' ha X.d_pos
end Fit.Stationary

end PL01.Family.TwoQuery.Pattern
