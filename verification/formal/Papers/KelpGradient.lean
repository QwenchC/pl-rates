import Papers.KelpWest
import Papers.KelpRadius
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
variable {M N O S₀ V₀ L₀ W₀ : ℝ → ℝ} {s' L' k' W' b' c' p' r' d' x' y' J' : ℝ}

def westFee (z α k s : ℝ) := f₂ z (width k) s (cornerLength k s) α
def velocity (z α k s d e : ℝ) :=
  d*m₂ (width k) (1/z) s+
    (s*d-k*e)*m₀ 1 (cornerLength k s) α/(cornerLength k s)^3

lemma west_rate (hz : 0<z) (hk : 0<M t) (h₁ : HasDerivAt M k' t)
    (h₂ : HasDerivAt N s' t) (α : ℝ) :
    HasDerivAt (fun v => westFee z α (M v) (N v))
      (z*M t*velocity z α (M t) (N t) k' s') t := by
  have hd := cornerLength_rate hk h₁ h₂
  have hw := (width_diff h₁.differentiableAt).hasDerivAt
  have hi : HasDerivAt (fun v => 1/width (M v)^2) (2*M t*k') t := by
    simp only [width_eq]
    simpa using! (h₁.pow 2).const_add (1:ℝ)
  let g := fun v => reach 1 (cornerLength (M v) (N v))^2
  have hg : HasDerivAt g (2*(deriv g t/2)) t := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact (corner_diff hd.differentiableAt).hasDerivAt
  have hh : HasDerivAt (fun v => reach (width (M v)) (N v)^2) (2*(deriv g t/2)) t := by
    simp only [corner_sq];exact hg
  have hl := cornerLength_pos hk (N t)
  have he := cost₂_deriv (t:=t) (W₀:=fun v => width (M v)) (L₀:=fun v => cornerLength (M v) (N v)) hz (width_pos _) hl hw h₂ hd hi hh hg α
  convert! he using 1
  unfold velocity
  field_simp
  rw [cornerLength_sq]
  ring

lemma cost_falling (hz : 0<z) (hk : 0<k) (hα : α∈Icc (0:ℝ) k) :
    Antitone (westFee z α k) := by
  have hd (t : ℝ) := west_rate hz (show 0<(fun _ => k) t from hk)
    (hasDerivAt_const _ _) (hasDerivAt_id' t) α
  apply antitone_of_deriv_nonpos
  · exact fun t => (hd t).differentiableAt
  intro u
  rw [(hd u).deriv,velocity]
  simp only [zero_mul,mul_zero,mul_one,zero_sub,zero_add]
  have hm := right_area one_pos hα.1 (hα.2.trans (cornerLength_ge k u))
  have hl := cornerLength_pos hk u
  apply mul_nonpos_of_nonneg_of_nonpos (mul_pos hz hk).le
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hm)
    (pow_nonneg hl.le _)

end PL01.Family.TwoQuery.Pattern
