import Papers.Irregular
import PL01.Asymptotic
/-! Nonattainment at smoothness two and the upper limit along a fixed orbit. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {κ : Param} {F : Smooth E} {x y v : E} {H : E →L[ℝ] E} {p h ℓ z r d : ℝ}

open InnerProductSpace
lemma second_order (hf : ContDiff ℝ 2 F.f) : Differentiable ℝ F.g := by
  rw [← gradient_eq F.grad]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.differentiable.comp
    ((hf.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero)

namespace Gauss
theorem not_attained (hi : Interior p ℓ) (h1 : 1 < h) (h2 : h < 1+boundary (param hi))
    (K : Smooth Plane → Prop) (hK : ∀ G, K G → ContDiff ℝ 2 G.f) {N : ℕ} (hN : 0 < N) :
    rate p ℓ h ^ N ∉ ratios K p ℓ h N := by
  rintro ⟨G,x,pl,hl,hn,_,hk,hx,he⟩
  have hit := ((eq_div_iff hx.ne').mp he).symm
  exact irregular_orbit hi h1 h2 pl hl hn hx hit hN (second_order (hK G hk) x)

theorem analytic_excluded (hi : Interior p ℓ) (h1 : 1 < h) (h2 : h < 1+boundary (param hi))
    {N : ℕ} (hN : 0 < N) : rate p ℓ h ^ N ∉ ratios realAnalytic p ℓ h N :=
  not_attained hi h1 h2 _ (fun _ a => contDiff_iff_contDiffAt.mpr fun x => (a x).contDiffAt) hN

theorem smooth_excluded (hi : Interior p ℓ) (h1 : 1 < h) (h2 : h < 1+boundary (param hi))
    {N : ℕ} (hN : 0 < N) {n : WithTop ℕ∞} (hn : 2 ≤ n) :
    rate p ℓ h ^ N ∉ ratios (fun G => ContDiff ℝ n G.f) p ℓ h N :=
  not_attained hi h1 h2 _ (fun _ a => a.of_le hn) hN
end Gauss

theorem terminal_rate (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 < h) (hh' : h < 2)
    (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    ∃ o, Tendsto (fun n => (step F h)^[n] x) atTop (𝓝 o) ∧ F.f o=0 ∧
      (DifferentiableAt ℝ F.g o → EventuallyRate F x h (scRate p h)) := by
  rcases hp'.eq_or_lt with he|ht
  · subst p
    have h0 : PL F (1/2) := by
      intro y
      linarith only [hn y,pl y]
    obtain ⟨u,hu,hf,_⟩ := regular_limit (by norm_num) (by norm_num) hh hh' h0 hn x
    refine ⟨u,hu,hf,fun _ ε hε => .of_forall fun n => ?_⟩
    rw [Function.iterate_succ_apply',sc_one]
    exact (endpoint_one pl hn _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (hn _))
  exact regular_limit hp ht hh hh' pl hn x

theorem terminal_irregular (hi : Interior p ℓ) (h1 : 1 < h)
    (h2 : h < 1+boundary (param hi)) (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u)
    (hx : 0 < F.f x) (he : ∀ n, F.f ((step F h)^[n] x)=rate p ℓ h^n*F.f x) :
    ∃ o, Tendsto (fun n => (step F h)^[n] x) atTop (𝓝 o) ∧ F.f o=0 ∧
      ¬ DifferentiableAt ℝ F.g o := by
  have h0 := zero_lt_one.trans h1
  have ht : h < 2 := by linarith only [h2,boundary_lt (param hi)]
  obtain ⟨o,ho,hf,hd⟩ := terminal_rate hi.hp hi.hp'.le h0 ht pl hn x
  have hg := strict_gap hi h1 h2
  exact ⟨o,ho,hf,fun hH => hg.not_ge ((hd hH).ge ((sc_pos hi.hp' h0).trans hg) hx he)⟩

end PL01.Family
