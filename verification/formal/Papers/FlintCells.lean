import Papers.FlintSmooth
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

structure Cells (D₀ : Tail K) (δ L : ℝ) : Prop where
  span : 1≤L*D₀.span δ
  one : ∀ a∈Set.Icc (0:ℝ) 1, |D₀.one δ (D₀.span δ*a)|≤L
  two : ∀ a∈Set.Icc (0:ℝ) 1, |D₀.two δ (D₀.span δ*a)|≤L
  det : ∀ a∈Set.Icc (0:ℝ) (1/4),∀ b∈Set.Icc (1/2:ℝ) (3/4),
      1≤L*D₀.det δ (D₀.span δ*a) (D₀.span δ*b)
  start : ∀ j, |(D₀.start δ).v j|≤L
  slope : ∀ j, |D₀.slope δ j|≤L


namespace Tail
variable (D₀ : Tail K)


lemma det_pos (x : ℝ × ℝ) (hx : x∈Set.Icc (0:ℝ) (1/4) ×ˢ Set.Icc (1/2:ℝ) (3/4)) :
    0<D₀.det 0 (D₀.span 0*x.1) (D₀.span 0*x.2) := by
  rw [base_det]
  have ha : 0<1-x.1 := by linarith only [hx.1.2]
  have hb : 0<1-x.2 := by linarith only [hx.2.2]
  have hc : 0<x.2-x.1 := by linarith only [hx.1.2,hx.2.1]
  have hd := D₀.pos
  positivity

lemma cells : ∀ᶠ x in regime,Cells D₀ x.2 x.1 := by
  have h₁ := compact_bound (F:=fun t a => D₀.one t (D₀.span t*a))
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) fun a _ =>
      (D₀.one_cda (x₀:=((0:ℝ),a)) contDiffAt_fst contDiffAt_snd rfl).continuousAt
  have h₂ := compact_bound (F:=fun t a => D₀.two t (D₀.span t*a))
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) fun a _ =>
      (D₀.two_cda (x₀:=((0:ℝ),a)) contDiffAt_fst contDiffAt_snd rfl).continuousAt
  have h₃ := compact_pos (F:=fun t (x : ℝ × ℝ) => D₀.det t (D₀.span t*x.1) (D₀.span t*x.2))
    (isCompact_Icc.prod isCompact_Icc) (fun x _ => D₀.det_cont x.1 x.2) D₀.det_pos
  have hf := eventually_all.mpr fun j => base_bound (D₀.smooth.v j).continuousAt
  have hg := eventually_all.mpr fun j => base_bound (D₀.slope_cda j).continuousAt
  filter_upwards [h₁,h₂,h₃,hf,hg,base_pos D₀.analytic.continuousAt D₀.pos] with
    x a b c f g u
  exact ⟨u,a,b,fun i hi j hj => c (i,j) ⟨hi,hj⟩,f,g⟩
end Tail

end PL01.Family.Coin.Fixed.Core.Star.Fair
