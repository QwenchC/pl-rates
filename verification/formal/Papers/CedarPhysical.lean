import Papers.CedarBoundary
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

namespace Patch
def coord (D : Patch A) (x : ℝ) := (x-D.center)/D.span
def branch (D : Patch A) (F : System) (x : ℝ) := D.root F (D.coord x)
def centerline (D : Patch A) (x : ℝ) : Point A := fun i => (D.main (D.coord x) i).re
def interior (D : Patch A) (x : ℝ) := |D.coord x|<1
def core (D : Patch A) (x : ℝ) := |D.coord x|≤1/2
lemma coord_an (D : Patch A) (x : ℝ) : AnalyticAt ℝ D.coord x := by
  have : D.coord=fun x => (x-D.center)*D.span⁻¹ := by funext u;rw [coord,div_eq_mul_inv]
  rw [this]
  exact (analyticAt_id.sub analyticAt_const).mul analyticAt_const

variable {D : Patch A} {x : ℝ}
lemma core.nh (h : D.core x) : D.interior x := lt_of_le_of_lt h (by norm_num : (1:ℝ)/2<1)
lemma interior.near (h : D.interior x) : ∀ᶠ y in 𝓝 x,D.interior y :=
  (D.coord_an x).continuousAt.abs.eventually_lt continuousAt_const h
lemma center_cont (D : Patch A) (i : Fin A.n) (x : ℝ) : ContinuousAt (fun u => D.centerline u i) x :=
  Complex.continuous_re.continuousAt.comp ((A.predict_diff (D.pred i.val) _).continuousAt.comp
    (Complex.continuous_ofReal.continuousAt.comp (D.coord_an x).continuousAt))
namespace Tested
variable {F : System} (H : D.Tested F)
include H
lemma time_coord (x : ℝ) : D.time (D.coord x)=x := by
  rw [time,coord,mul_div_cancel₀ _ H.span_pos.ne'];ring
lemma coord_time (t : ℝ) : D.coord (D.time t)=t := by
  rw [coord,time,add_sub_cancel_left,mul_div_cancel_left₀ _ H.span_pos.ne']
lemma satisfies (h : D.interior x) : F.real A.n x (D.branch F x)=0 := by
  have he := H.system (show |D.coord x|≤1 from le_of_lt h)
  rw [H.time_coord] at he
  exact he

lemma branch_an (h : D.interior x) (i : Fin A.n) :
    AnalyticAt ℝ (fun y => D.branch F y i) x := by
  have hx : ‖(D.coord x:ℂ)‖<1 := by simpa [interior] using h
  have hh := (H.analytic hx).restrictScalars (𝕜:=ℝ)
  let P : State A →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have he := ((Complex.reCLM.comp P).analyticAt _).comp hh
  have hc := (he.comp (Complex.ofRealCLM.analyticAt (D.coord x))).comp (D.coord_an x)
  apply hc.congr
  filter_upwards [h.near] with s hs
  change (D.analyticRoot F (D.coord s) i).re=D.root F (D.coord s) i
  rw [H.real (show |D.coord s|≤1 from le_of_lt hs),lift,Complex.ofReal_re]
lemma error (h : D.interior x) (i : Fin A.n) :
    |D.branch F x i-D.centerline x i|≤D.r/8 := by
  have hb := (norm_le_pi_norm _ i).trans (H.near (show |D.coord x|≤1 from le_of_lt h))
  simp only [lift,Complex.norm_real,Real.norm_eq_abs] at hb
  rw [branch,root,realPoint,centerline,add_sub_cancel_left,abs_mul,abs_of_pos H.radius_pos]
  exact (mul_le_mul_of_nonneg_left hb H.radius_pos.le).trans_eq (by ring)
end Tested
end Patch

end PL01.Family.TwoQuery.Slate
