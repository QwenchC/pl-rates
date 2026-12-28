import Papers.AsterTangent
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual

open Module Planar
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p H : ℝ}

def Exact (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p H q : ℝ) : Prop :=
  (6≤finrank ℝ E → IsLeast (risks E p H (fun _ => True)) q) ∧
  (5≤finrank ℝ E → IsLeast (risks E p H (fun M => M []=0)) q) ∧
  (3≤finrank ℝ E → IsLeast (risks E p H SpanRule) q)

lemma exact_of {a R z w q d β δ : ℝ} {P T : Law a} (C : Certificate P T q d β δ)
    (B : Bridge a R z w) (ha : a=p/(1-p)) (hp : 0<p) (hp' : p<1)
    (hH : 0<H) (hq : q*initial a R≤ terminal a w z) : Exact E p H q := by
  subst a
  exact Planar.minimax C B hp hp' hH hq

namespace Fit.Stationary
variable {X : Fit} (M : X.Stationary)
include M
theorem exact_value (B : Bridge X.a X.R X.z X.radius)
    (ha : X.a=p/(1-p)) (hp : 0<p) (hp' : p<1) (hH : 0<H) :
    Exact E p H X.Q := exact_of M.certificate B ha hp hp' hH M.terminal.le

theorem vary {r x y F₀ F₂ J₀ J₂ d : ℝ → ℝ} {m : ℝ}
    (hd : d 0=X.d) (hx : x 0=X.x)
    (hd' : DifferentiableAt ℝ d 0) (hx' : DifferentiableAt ℝ x 0)
    (paths : ∀ᶠ t in 𝓝 0, ∃ Y Z,First (x t) (y t) X.z X.R (F₀ t) (F₂ t) Y ∧
      Second (x t) (y t) X.z (r t) (J₀ t) (J₂ t) Z)
    {f : ℝ → ℝ} (he : ∀ᶠ t in 𝓝 0,
      f t=X.due (r t) (d t) (x t) (y t) (F₀ t) (F₂ t) (J₀ t) (J₂ t))
    (hz : f 0=0) (hf : HasDerivAt f m 0) : m=0 := by
  apply Dual.stationary (u:=X.u) (v:=X.u*X.x) hd' hx' hz (by rw [hx]) _ hf
  filter_upwards [paths,he] with t ht eq
  obtain ⟨Y,Z,hy,hz⟩ := ht
  rw [hd,eq]
  exact M.tangent hy hz (d t)
end Fit.Stationary

end PL01.Family.TwoQuery.Pattern
