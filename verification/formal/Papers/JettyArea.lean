import Papers.JettyLoss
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

lemma sf_early (hz : 0<z) (hW : 0<W) (hu : u∈Icc 0 (reach W (1/z))) :
    shortfall z W u=0 := by
  have ht := cap_anti hW hu.1 hu.2
  rw [cap_reach hW (one_div_pos.mpr hz).le] at ht
  have h := mul_le_mul_of_nonneg_left ht hz.le
  rw [show z*(reach W (1/z)*(1/z))=reach W (1/z) by field_simp] at h
  exact max_eq_right (sub_nonpos.mpr (hu.2.trans h))

lemma sf_late (hz : 0<z) (hW : 0<W) (hu : reach W (1/z)≤u) :
    shortfall z W u=u-z*cap W u := by
  have ht := mul_le_mul_of_nonneg_left (cap_step hW (one_div_pos.mpr hz).le hu) hz.le
  rw [show z*(u*(1/z))=u by field_simp] at ht
  exact max_eq_left (sub_nonneg.mpr ht)

lemma bill_zero (hz : 0<z) (hW : 0<W) (hr : r∈Icc 0 (reach W (1/z))) :
    bill z W r=0 := by
  have h : EqOn (shortfall z W) (fun _ => 0) (uIcc (0:ℝ) r) := by
    rw [uIcc_of_le hr.1]
    exact fun _ hu => sf_early hz hW ⟨hu.1,hu.2.trans hr.2⟩
  rw [bill,intervalIntegral.integral_congr h]
  simp

lemma bill_end (hz : 0<z) (hW : 0<W) (h : k∈Icc 0 (1/z)) :
    bill z W (reach W k)=z*sag W (1/z) k := by
  have hs : Sector W (1/z) k := ⟨hW,h.1,h.2⟩
  have hr := reach_pos hW (1/z)
  have hi := (sf_cont z W).intervalIntegrable (μ:=volume)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (reach W (1/z))) (hi _ (reach W k))
  have hc : EqOn (shortfall z W) (fun u => u-z*cap W u)
      (uIcc (reach W (1/z)) (reach W k)) := by
    rw [uIcc_of_le hs.sorted]
    exact fun _ hu => sf_late hz hW hu.1
  have hb := bill_zero hz hW (right_mem_Icc.mpr hr.le)
  rw [bill] at hb ⊢
  rw [← ha,hb,zero_add,intervalIntegral.integral_congr hc,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      ((show Continuous (fun u => z*cap W u) from continuous_const.mul (cap_cont W)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,hs.area_eq,Sector.first_eq,sag_eq]
  field_simp

end PL01.Family.TwoQuery.Pattern
