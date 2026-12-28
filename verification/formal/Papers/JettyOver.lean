import Papers.JettyLimit
import Papers.JettyArea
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

lemma bill_tail (hz : 0<z) (hW : 0<W) (hr : W≤R) :
    bill z W R=z*sag W (1/z) 0+(R^2-W^2)/2 := by
  have h₀ := bill_end hz hW (left_mem_Icc.mpr (one_div_pos.mpr hz).le)
  rw [reach_nil hW] at h₀
  have hc : EqOn (shortfall z W) (fun x => x) (uIcc W R) := by
    rw [uIcc_of_le hr]
    intro u hu
    rw [shortfall,beyond hW hu.1,mul_zero,sub_zero,max_eq_left (hW.le.trans hu.1)]
  have hi := (sf_cont z W).intervalIntegrable (μ:=volume)
  rw [← h₀,bill,bill,← intervalIntegral.integral_add_adjacent_intervals (hi 0 W) (hi W R),
    intervalIntegral.integral_congr hc,integral_id]

lemma bill_as_gap (hv : 0<v) (hh : 0<h) (hk : k∈Icc (0:ℝ) h) :
    bill (1/h) v (reach v k)=gap v h k := by
  have ha := bill_end (one_div_pos.mpr hh) hv (show k∈Icc (0:ℝ) (1/(1/h)) by simpa)
  rw [ha,one_div_one_div,gap]
  ring

lemma bill_first (hk : 0<k) (hα : 0≤α) :
    (1-x)*bill (1/k) 1 (reach 1 α)=if α≤k then f₀ x k α else 0 := by
  split
  next ha => rw [bill_as_gap one_pos hk ⟨hα,ha⟩,f₀]
  next ha =>
    have ht := reach_anti one_pos hk.le (le_of_not_ge ha)
    rw [bill_zero (one_div_pos.mpr hk) one_pos ⟨(reach_pos one_pos _).le,by simpa⟩,mul_zero]
lemma bill_second (hz : 0<z) (_hW : 0<W) (h : α∈Icc (0:ℝ) k)
    (hr : reach 1 k=W) :
    bill z W (reach 1 α)=f₂ z W 0 k α := by
  rw [← hr,bill_tail hz (reach_pos one_pos k) (reach_anti one_pos h.1 h.2),f₂,m₁]
  ring

end PL01.Family.TwoQuery.Pattern
