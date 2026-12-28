import Papers.LoomUniform
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def Follows (K : Couple N k) (p : Ix N) (η b ε : ℝ) :=
  ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N, 0<x.1 →
    earn (K.block x.1)*((K.row x.1).t^2/2-
      height K.test (x.1,perturbed K.toGerm p η (x,Z))) ≤
      x.2^2*(-b*units Z p-ε)

theorem stay (K : Couple N k) (hp : 0<p.val) (hc : coeff N p=1) (hb : b< slopeK p/2) :
    ∃ η>0,∃ ε>0,Follows K p η b ε := by
  obtain ⟨η,hη,he⟩ := efficiency (by have := K.hn;omega) hp hc hb
  obtain ⟨ε,hε,hq⟩ := delta_cost K.toGerm p hη he
  have hu : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N,triangular Z → 0<x.1 →
      earn (K.block x.1)*((K.row x.1).t^2/2-height K.test (x.1,perturbed K.toGerm p η (x,Z))) ≤
      x.2^2*excessQ K.toGerm p η x.1 x.2 ε Z := by
    apply uniform (compact_globe _)
    intro Z _
    have hd : Tendsto (fun y : RunSpace N => y.1.1) (𝓝 ((0,0),Z)) (𝓝 0) :=
      (continuousAt_fst.fst)
    have ev := hd.eventually (eventually_nhdsWithin_iff.mp K.points)
    filter_upwards [(perturb_limit K.toGerm p η Z).eventually (K.defect hε),ev] with y h hy hZ hδ
    have h₁ := hy hδ
    have hh := h hδ (reply_clean _ _ _ _ _)
    exact h₁.central K.hk (good_adjust hZ p η) (good_wind hZ p η) _ _ ε hh
  refine ⟨η,hη,ε,hε,?_⟩
  filter_upwards [hu,hq] with x h hk Z hz hd
  exact (h Z hz hz.1 hd).trans (mul_le_mul_of_nonneg_left (hk Z hz) (sq_nonneg _))

end PL01.Family.Coin.Fixed.Core.Star
