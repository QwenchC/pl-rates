import Papers.GustTight
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

def referenceCost := 20000000*(1+factor)^2
lemma ref_big : 20000000≤referenceCost := by
  have hv : 0≤factor := by unfold factor;linarith only [up]
  unfold referenceCost
  nlinarith only [hv,sq_nonneg factor]

namespace Shared
variable (H : Shared D)
include H

theorem control : Control D referenceCost := by
  have he := H.coarse_control
  have hn := ref_big
  have hc : 20000000*D.coarse^2≤referenceCost*D.r^2 := by
    rw [referenceCost,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.cp.le H.close_scale 2) (by norm_num)
  exact ⟨he.big.trans hn,⟨H.rp.le,H.ru⟩,H.δp,H.τp,H.δτ,H.ratio,H.model,H.minor,H.ca,H.cb,
    H.ea.trans (mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)),
    H.eb.trans (mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)),
    he.normC.trans hn,he.normD.trans hn,he.center.trans hn,he.ct.trans hn,
    he.first.trans hc,he.last.trans hc,he.value.trans hc,he.upper.trans (add_le_add le_rfl hc),
    (sub_le_sub_left hc 1).trans he.credit0,
    he.slacks.trans (mul_le_mul_of_nonneg_left hc H.τp.le)⟩

theorem bounded (N : ℝ) : Control D (max N referenceCost) ∧ ‖D.A‖≤ max N referenceCost :=
  ⟨H.control.mono (le_max_right _ _),H.first.trans
    ((show (8:ℝ)≤referenceCost by linarith only [ref_big]).trans (le_max_right _ _))⟩

theorem estimates (pos : Position D N t j) (he : ε≤D.r^2)
    (hf : ‖f‖≤ε*‖negGrad D.F (t • (D.y+j))‖) (h : Supporting D t j f R) :
    Estimates D (perturb D t j) (R-D.C) (constant (max N referenceCost)) := by
  have hN := le_max_left N referenceCost
  have hg : Position D (max N referenceCost) t j := by
    rcases pos with ⟨x,hx,a,b⟩|⟨x,hx,η,hη,a,b⟩
    · exact Or.inl ⟨x,⟨hx.1,hx.2.trans hN⟩,a,b⟩
    exact Or.inr ⟨x,⟨(neg_le_neg hN).trans hx.1,hx.2.trans hN⟩,η,hη,a,b⟩
  exact size (H.bounded N).1 (H.bounded N).2 hg he hf h
end Shared

end PL01.Family.Coin.Noise.Growth
