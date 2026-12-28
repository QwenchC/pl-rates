import Papers.TailBasin
import Family.Zigzag
/-! The endpoint optimum, the two-sided basin bound and the limiting quadratic examples. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {p ℓ h r : ℝ}
theorem endpoint_values (H : Valid p ℓ) (he : ℓ=p ∨ p=1) :
    bestStep p ℓ = 2/(1+p) ∧ optimum p ℓ = ((1-p)/(1+p))^2 := by
  have hp := H.hp
  have hp' := H.hp'
  have hi : ¬ Interior p ℓ := by
    intro hi
    rcases he with he|he <;> linarith only [hi.hp',hi.hl',he]
  have h0 : 0 < 2/(1+p) := by positivity
  rw [optimum,bestStep,dite_eq_right hi,rate,ite_eq_right h0.not_ge,dite_eq_right hi,scRate]
  have h1 : 1-p*(2/(1+p)) = (1-p)/(1+p) := by field_simp;ring
  have h2 : 2/(1+p)-1=(1-p)/(1+p) := by field_simp;ring
  simp only [h1,h2,max_self,and_self]

theorem terminal_quadratic (H : Valid p ℓ) (h : ℝ) :
    ∃ (s : ℝ) (F : Smooth Plane), s ∈ Set.Icc p 1 ∧
      (∀ y, F.f y=s/2*‖y‖^2 ∧ F.g y=s • y) ∧ PL F p ∧ Strong F ℓ ∧
      0 < F.f axes.e ∧ ∀ y, F.f (step F h y)=scRate p h*F.f y := by
  have he : ∃ s ∈ Set.Icc p 1, scRate p h=(1-h*s)^2 := by
    rcases le_total (h-1) (1-p*h) with he|he
    · exact ⟨p,⟨le_rfl,H.hp'⟩,by rw [scRate,max_eq_left he,mul_comm p h]⟩
    exact ⟨1,⟨H.hp',le_rfl⟩,by rw [scRate,max_eq_right he];ring⟩
  obtain ⟨s,hs,h1⟩ := he
  have hp := H.hp.trans_le hs.1
  refine ⟨s,quad Plane hp.le hs.2,hs,fun _ => ⟨rfl,rfl⟩,quad_pl _ _ hs.1,
    strong_quad _ _ (H.hl'.trans hs.1),?_,fun y => ?_⟩
  · change 0 < s/2*‖axes.e‖^2;rw [axes.en];positivity
  rw [h1];exact quad_step hp.le hs.2 y h

theorem Tail.both [CompleteSpace E] [FiniteDimensional ℝ E] (D : Tail E κ r) (x : E) :
    κ.p/2*‖x-D.endPt‖^2 ≤ D.trace.objective.f x ∧
    D.trace.objective.f x ≤ ‖x-D.endPt‖^2/2 := by
  have h := upper_quad D.trace.objective D.endPt
  have h0 := D.basin.zero
  have hn : D.trace.objective.g D.endPt=0 := by
    have he := h (D.endPt-D.trace.objective.g D.endPt)
    rw [h0,sub_self,norm_zero] at he
    have hh := D.trace.objective_nn (D.endPt-D.trace.objective.g D.endPt)
    exact norm_eq_zero.mp (by nlinarith only [he,norm_nonneg (D.trace.objective.g D.endPt),hh])
  have hh := h x
  rw [h0,hn,norm_zero,sub_zero] at hh
  exact ⟨D.growth _,by linarith only [hh]⟩
end PL01.Family
