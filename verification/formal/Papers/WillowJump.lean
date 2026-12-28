import Papers.WillowPieces
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

lemma gradient_diff (h : DifferentiableAt ℝ (deriv objective) (ratio x)) :
    DifferentiableAt ℝ gradient x :=
  (h.comp x (ratio_smooth x).differentiableAt).neg

theorem second_jump : ¬DifferentiableAt ℝ (deriv objective) p₂ := by
  intro h
  have hx := gradient_diff (x:=Gamma.mark) h
  have hg := ordered.2.1
  have hb := ordered.2.2.1
  have h₁ := right_mem_Icc.mpr hg.le
  have h₂ := left_mem_Icc.mpr hb.le
  have hu := deriv_agree hg (f:=gradient) (g:=Gamma.readrate)
    (fun _ hu => gradient_G hu) h₁ hx (Gamma.readrate_an (Gamma.domain h₁)).differentiableAt
  have hv := deriv_agree hb (f:=gradient) (g:=Beta.readrate)
    (fun _ hu => gradient_B hu) h₂ hx (Beta.readrate_an (Beta.domain h₂)).differentiableAt
  linarith [CornerTwoG.bound.2,CornerTwoB.bound.1]

theorem first_jump : ¬DifferentiableAt ℝ (deriv objective) p₁ := by
  intro h
  have hx := gradient_diff (x:=Beta.mark) h
  have hb := ordered.2.2.1
  have ha := ordered.2.2.2.1.trans ordered.2.2.2.2
  have h₁ := right_mem_Icc.mpr hb.le
  have h₂ := left_mem_Icc.mpr ha.le
  have hu := deriv_agree hb (f:=gradient) (g:=Beta.readrate)
    (fun _ hu => gradient_B hu) h₁ hx (Beta.readrate_an (Beta.domain h₁)).differentiableAt
  have hv := deriv_agree ha (f:=gradient) (g:=Alpha.readrate)
    (fun _ hu => gradient_A hu) h₂ hx (Alpha.readrate_an (Alpha.domain h₂)).differentiableAt
  linarith [CornerOneB.bound.2,CornerOneA.bound.1]

end PL01.Family.TwoQuery.Slate
