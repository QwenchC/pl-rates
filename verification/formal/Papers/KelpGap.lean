import Papers.JettyOver
import Papers.LarkIntegral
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

lemma right_area (hv : 0<v) (hk : 0≤k) (hh : k≤h) : 0≤ m₀ v h k := by
  have H : Sector v h k := ⟨hv,hk,hh⟩
  rw [← H.area_eq]
  exact intervalIntegral.integral_nonneg H.sorted (fun _ _ => cap_nn _ _)
lemma left_area (hv : 0<v) (hh : 0≤h) (hk : h≤k) : m₀ v h k≤0 := by
  have he : m₀ v h k= -m₀ v k h := by rw [m₀,m₀,angle,angle];ring
  rw [he]; exact neg_nonpos.mpr (right_area hv hh hk)

lemma gap_rate (hv : 0<v) (hh : 0<h) (k : ℝ) :
    HasDerivAt (fun t => gap v t k) (m₀ v h k/h^2) h := by
  have h₀ := hasDerivAt_const h v
  have h₁ := hasDerivAt_const h k
  have h₂ := hasDerivAt_const h (1/v^2)
  have h₃ : HasDerivAt (fun _ => reach v k^2) (2*0) h := by simpa using hasDerivAt_const h (reach v k^2)
  have hg := Slate.Variation.gap_slope hv (show 0<(fun t => t) h from hh)
    h₀ (hasDerivAt_id' h) h₁ h₂ h₃
  simpa using hg

lemma gap_mono (hv : 0<v) (hk : 0≤k) (hh : 0<h) (hle : k≤h) (he : h≤l) :
    gap v h k≤gap v l k := by
  have h₀ (t) (ht : t∈Icc h l) := gap_rate hv (hh.trans_le ht.1) k
  have H : MonotoneOn (fun t => gap v t k) (Icc h l) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t ht => (h₀ t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h₀ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hu := interior_subset ht
    rw [(h₀ t hu).deriv]
    exact div_nonneg (right_area hv hk (hle.trans hu.1)) (sq_nonneg _)
  exact H (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he

lemma gap_pos (hv : 0<v) (hh : 0<h) (hk : 0<k) : 0≤gap v h k := by
  rcases le_total k h with he|he
  · simpa using gap_mono hv hk.le hk le_rfl he
  have h₀ (t) (ht : t∈Icc h k) := gap_rate hv (hh.trans_le ht.1) k
  have H : AntitoneOn (fun t => gap v t k) (Icc h k) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun t ht => (h₀ t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h₀ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hu := interior_subset ht
    rw [(h₀ t hu).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (left_area hv (hh.le.trans hu.1) hu.2) (sq_nonneg _)
  simpa using H (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he

end PL01.Family.TwoQuery.Pattern
