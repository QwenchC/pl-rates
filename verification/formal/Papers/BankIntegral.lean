import Papers.BankDensity
import Papers.BankPolicy
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

open Cert

/-- Lift a certified envelope to the original contact-arc integral, including both endpoints. -/
theorem integrate (D : Band (B.z^2) ℓ) (K : B.Radial ∨ B.Straight)
    (I : B.Interior B.tiltMap c) (hk : 0<k) (hh : 0≤h) (hu : h≤height B)
    (hm : Mirror.Weave.ratio B≤ m) (ht : m≤1) (C : Cover (B.z^2) ℓ h m a) :
    B.integral B.tiltMap k≤k*a := by
  obtain ⟨f,J,_,hd,hb,hf⟩ := C
  have der (t : ℝ) (he : t∈B.arcSet) :
      HasDerivAt (fun u => k*J (shift B u)) (k*(f (shift B t)*speed B t)) t :=
    ((hd (shift B t)).comp t (shift_d he)).const_mul k
  have cont : ContinuousOn (fun t => (1-B.S t)*(B.scaleM B.tiltMap k t*B.j B.tiltMap t)) B.arcSet := by
    intro t he
    have W := I.room _ he
    exact ((continuousAt_const.sub (B.cont_S he)).mul ((W.sc k).mul W.jc)).continuousWithinAt
  unfold integral
  refine le_trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g:=fun u => k*J (shift B u)) (g':=fun t => k*(f (shift B t)*speed B t)) B.span.le
    (fun t he => (der t he).continuousAt.continuousWithinAt)
    (fun t he => (der t (Ioo_subset_Icc_self he)).hasDerivWithinAt)
    (cont.integrableOn_Icc) ?_) ?_
  · intro t he
    have hx : t∈B.arcSet := Ioo_subset_Icc_self he
    have hy := Mirror.Weave.yp hx
    have N : Node B t (B.z^2) (t/B.z) := ⟨K,hx,rfl,rfl,⟨D,hy⟩⟩
    exact N.density (I.room _ hx) hk hh hu hm ht (hf _ hy)
  rw [shift_start,shift_end,← mul_sub]
  exact mul_le_mul_of_nonneg_left hb hk.le

theorem line_budget {F : Frame p ℓ} (D : F.Spot B.z) (hl : 3/4≤ℓ) (A : B.Straight) :
    B.integral B.tiltMap B.initial≤B.initial := by
  have Z := band D hl
  have hg := Cutoff.gs_bound D B.run.hz
  obtain ⟨m,hm,hu,C⟩ := chooseLine Z (ru B) (ratio_bound A hg hl)
  simpa only [mul_one] using integrate Z (Or.inr A) (Bend.line D hl A)
    Straight.kpos le_rfl (height_nn B) hm hu C

theorem round_budget {F : Frame p ℓ} (D : F.Spot B.z) (hl : 3/4≤ℓ) (A : B.Radial) :
    B.integral B.tiltMap L≤L-B.exitCost B.tiltMap := by
  have Z := band D hl
  have hg := Cutoff.gs_bound D B.run.hz
  obtain ⟨h,b,hh,hu,hb,C⟩ := chooseRound Z (height_nn B) (height_bound A hg hl)
    (cap_small A hl) (cap_large A hl) (large_fee A hg hl)
  apply (integrate Z (Or.inl A) (Bend.radial D hl A) B.lp hh hu (ru B) le_rfl C).trans
  rw [← tax_eq A]
  linarith only [mul_le_mul_of_nonneg_left hb B.lp.le]

end PL01.Family.PG.Transfer.Seed.Bank
