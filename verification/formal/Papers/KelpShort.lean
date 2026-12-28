import Papers.KelpFirst
import Papers.ElmRebate
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def trimHeight (α k : ℝ) := √(α^2-k^2)
lemma tip (hk : 0≤k) (ha : k≤α) :
    reach (width k) (trimHeight α k)=reach 1 α := by
  apply reach_eq (width_pos _) (reach_pos one_pos _)
  rw [width_eq,trimHeight,Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hk ha _)),
    reach_sq one_pos,one_div_one_div]
  ring
lemma cap_bound (hz : 0<z) (hk : 0≤k) (ha : k≤α) (hb : 0≤b)
    (hd : z*sag (width k) (1/z) (trimHeight α k)≤b ∨
      z*sag (width k) (1/z) 0+((reach 1 α)^2-(width k)^2)/2+
        z*Slate.refund (width k) (reach 1 α)≤b) :
    bill z (width k) (reach 1 α)≤b := by
  have hp := width_pos k
  have he := tip hk ha
  rcases le_total (trimHeight α k) (1/z) with h₁|h₂
  · have ht : trimHeight α k∈Icc (0:ℝ) (1/z) := ⟨Real.sqrt_nonneg _,h₁⟩
    rw [← he,bill_end hz hp ht]
    exact hd.elim id (fun h => (Slate.refund_bound hp hz ht.1 ht.2 he).trans h)
  rw [← he,bill_zero hz hp ⟨(reach_pos hp _).le,reach_anti hp (one_div_pos.mpr hz).le h₂⟩]
  exact hb


end PL01.Family.TwoQuery.Pattern
