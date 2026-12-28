import Papers.KelpGap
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

lemma gap_identity (hh : 0<h) : gap v h k-m₁ v h k= -m₀ v h k/h := by
  rw [gap,sag_eq]
  field_simp;ring

lemma m₁_top (hL : HasDerivAt (fun u => reach 1 (L₀ u)^2) (2*p') t) (α : ℝ) :
    HasDerivAt (fun u => m₁ 1 (L₀ u) α) (-p') t := by
  convert! (hL.const_sub (reach 1 α^2)).div_const (2:ℝ) using 1
  ring

lemma cost₂_deriv (hz : 0<z) (hw : 0<W₀ t) (hl : 0<L₀ t)
    (hW : HasDerivAt W₀ W' t) (hs : HasDerivAt S₀ s' t) (hL : HasDerivAt L₀ L' t)
    (hi : HasDerivAt (fun u => 1/(W₀ u)^2) J' t)
    (hr : HasDerivAt (fun u => reach (W₀ u) (S₀ u)^2) (2*p') t)
    (hc : HasDerivAt (fun u => reach 1 (L₀ u)^2) (2*p') t) (α : ℝ) :
    HasDerivAt (fun u => f₂ z (W₀ u) (S₀ u) (L₀ u) α)
      (z*(m₂ (W₀ t) (1/z) (S₀ t)*J'/2+
        (S₀ t*L'-s'*L₀ t)*m₀ 1 (L₀ t) α/(L₀ t)^2)) t := by
  have ha := Slate.Variation.sag_slope hw hW (hasDerivAt_const t (1/z)) hs hi hr
  have hb := m₁_top hc α
  have hg := (gap_rate one_pos hl α).comp t hL
  have he := ((ha.const_mul z).add (((hs.const_mul z).const_sub 1).mul hb)).add
    ((hs.const_mul z).mul hg)
  convert! he using 1
  simp only [Function.comp_apply]
  rw [gap,sag_eq]
  field_simp
  ring

end PL01.Family.TwoQuery.Pattern
