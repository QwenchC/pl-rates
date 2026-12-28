import Papers.ArcSpan
/-! Paper III. A combined statement with ordinary rank and contact tests.
The tangent conclusion for a differentiable deformation. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

lemma stationary {u v : ℝ} {h x S : ℝ → ℝ}
    (hh : DifferentiableAt ℝ h 0) (hx : DifferentiableAt ℝ x 0)
    (hz : S 0=0) (hc : u*x 0=v)
    (hl : ∀ᶠ t in 𝓝 0, (h t-h 0)*(u*x t-v)+S t ≤ 0)
    (hd : HasDerivAt S δ 0) : δ=0 := by
  have he : IsLocalMax (fun t => (h t-h 0)*(u*x t-v)+S t) 0 := by
    filter_upwards [hl] with t ht
    simpa only [hz,sub_self,zero_mul,add_zero] using ht
  have H := he.hasDerivAt_eq_zero
    (((hh.hasDerivAt.sub_const (h 0)).mul
      ((hx.hasDerivAt.const_mul u).sub_const v)).add hd)
  simpa [hc] using H

namespace Coin
variable {V x B c r s w z p : ℝ} {P T : Law (p/(1-p))}

theorem from_geometry (C : Certificate P T Q d β δ)
    (hp : 0<p) (hp' : p<1) (hd : 0<d) (hc : 0 ≤ x/B)
    (hV : V ∈ Ico (0:ℝ) 1) (hb : 0<b)
    (hw : ∀ t ∈ Ioc V 1,b ≤ T.ω t)
    (hs : ∀ᵐ t ∂(T.law 1).μ,t ∈ Icc V 1)
    (h0 : 0 < atom T 0 V) (h2 : 0 < T.ψ V 2)
    (h : r*z ≠ s*w)
    (hu : trace T V (r • direct B c + s • (unit0-(x/B) • unit1)))
    (hv : trace T V (w • direct B c + z • (unit0-(x/B) • unit1)))
    (hk : (∃ k : ℝ, k≠0 ∧ trace T V (k • unit1)) ∨ 0<atom P 1 1) :
    ∃ (d₁ δ₁ d₂ δ₂ ε : ℝ), 0<ε ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
      ∀ F : Smooth V, Lift.convexPL p F → 0<F.f 0 →
      (F.f (Oracle.query F (policy d₁ β δ₁) 2)+F.f (Oracle.query F (policy d₂ β δ₂) 2))/2 ≤
        (Q-ε)*F.f 0 := by
  obtain ⟨R⟩ := profile (div_pos hp (sub_pos.mpr hp')) hV hb hw hs h0 h2
    (arc_pair hd hc h hu hv hk)
  exact improvement C R hp hp' hd

end Coin
end TwoQuery.Dual
end PL01.Family
