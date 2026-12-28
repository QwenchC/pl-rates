import Papers.VariableData
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Charts.Coordinates
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Module Interp
open scoped RealInnerProductSpace Classical
variable {α β : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)}
  {P : α → Prop} {f g : α → ℝ} {j : β → α} {L : Logic}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}


/-- First-order definability using ordered-ring terms and graphs of unary analytic
functions restricted to the unit interval [-1,1]. Coordinates are given by R.
This grammar has no change-of-parameter or inverse-function rule. -/
inductive Restricted : {α : Type} → Subring (α → ℝ) → (α → Prop) → Prop
  | pos {α : Type} {R : Subring (α → ℝ)} {f : α → ℝ} (h : f ∈ R) :
      Restricted R (fun z => 0 < f z)
  | analytic {α : Type} {R : Subring (α → ℝ)} {f g : α → ℝ} {H : ℝ → ℝ}
      (h : f ∈ R) (k : g ∈ R) (ha : AnalyticOnNhd ℝ H (Icc (-1:ℝ) 1)) :
      Restricted R (fun z => f z ∈ Icc (-1:ℝ) 1 ∧ H (f z)=g z)
  | both {α : Type} {R : Subring (α → ℝ)} {P Q : α → Prop}
      (h : Restricted R P) (k : Restricted R Q) : Restricted R (fun z => P z ∧ Q z)
  | flip {α : Type} {R : Subring (α → ℝ)} {P : α → Prop} (h : Restricted R P) :
      Restricted R (fun z => ¬P z)
  | ex {α : Type} {R : Subring (α → ℝ)} {P : α → ℝ → Prop}
      (h : Restricted (grow R) (fun z => P z.1 z.2)) :
      Restricted R (fun z => ∃ t, P z t)

lemma sine [Full R] (h : f ∈ R) (k : g ∈ R) :
    Restricted R (fun z => restrictedSine (f z) (g z)) := by
  let c := Real.pi/2
  have hc : 0 < c := half_pos Real.pi_pos
  have he : AnalyticOnNhd ℝ (fun u : ℝ => sin (c*u)) (Icc (-1:ℝ) 1) := by
    intro u _
    exact analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)
  have hs : (fun z => f z*c⁻¹) ∈ R := R.mul_mem h (Full.constants _)
  have eq : (fun z => restrictedSine (f z) (g z)) =
      (fun z => f z*c⁻¹ ∈ Icc (-1:ℝ) 1 ∧ sin (c*(f z*c⁻¹))=g z) := by
    ext z
    rw [←div_eq_mul_inv,mul_div_cancel₀ _ hc.ne',mem_Icc,le_div_iff₀ hc,div_le_iff₀ hc,
      neg_one_mul,one_mul, and_assoc]
    rfl
  rw [eq]
  exact Restricted.analytic hs k he

lemma translated (h : Formula R P) [Full S] (e : Over R S j) :
    Restricted S (fun z => P (j z)) := by
  induction h generalizing β with
  | pos h => exact .pos (e _ h)
  | sine h k => exact sine (e _ h) (e _ k)
  | both _ _ ha hb => exact .both (ha e) (hb e)
  | flip _ ha => exact .flip (ha e)
  | reindex _ k hi => exact hi (k.comp e)
  | some_real _ hi => exact .ex (hi ((e.comp (.first S)).adjoin (last _)))

end PL01.Family.RealSigns.Charts.Coordinates
