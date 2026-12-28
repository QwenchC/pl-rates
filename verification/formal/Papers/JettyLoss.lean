import Papers.PetalAdmit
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

def shortfall (z W u : ℝ) := max (u-z*cap W u) 0
def bill (z W R : ℝ) := ∫ u in (0:ℝ)..R,shortfall z W u

lemma sf_cont (z W : ℝ) : Continuous (shortfall z W) :=
  (continuous_id'.sub (continuous_const.mul (cap_cont W))).max continuous_const
lemma sf_nn (z W u : ℝ) : 0≤ shortfall z W u := le_max_right _ _
lemma cap_nn (v u : ℝ) : 0≤cap v u := sqrt_nonneg _
lemma beyond (hv : 0<v) (hu : v≤u) : cap v u=0 := by
  have hn : 1≤u/v := (one_le_div hv).mpr hu
  apply Real.sqrt_eq_zero_of_nonpos
  nlinarith
lemma width_cmp (hv : 0<v) (hw : v≤w) (hu : 0≤u) : cap v u≤cap w u := by
  unfold cap
  apply sqrt_le_sqrt
  have h := div_le_div_of_nonneg_left hu hv hw
  exact sub_le_sub_left (pow_le_pow_left₀ (div_nonneg hu (hv.le.trans hw)) h 2) _
lemma sf_mono (hz : 0<z) (hv : 0<v) (hw : v≤w) (hu : 0≤u) :
    shortfall z w u≤ shortfall z v u :=
  max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left (width_cmp hv hw hu) hz.le) _) le_rfl
lemma bill_mono (hz : 0<z) (hv : 0<v) (hw : v≤w) (hR : 0≤R) :
    bill z w R≤bill z v R :=
  intervalIntegral.integral_mono_on hR ((sf_cont _ _).intervalIntegrable _ _)
    ((sf_cont _ _).intervalIntegrable _ _) (fun _ hu => sf_mono hz hv hw hu.1)
lemma sf_le (hz : 0<z) (W : ℝ) (hu : 0≤u) : shortfall z W u≤u :=
  max_le (sub_le_self _ (mul_nonneg hz.le (cap_nn _ _))) hu

lemma bill_grow (hz : 0<z) (W : ℝ) (hr : 0≤r) (h : r≤R) :
    r^2/2-bill z W r≤R^2/2-bill z W R := by
  have hs := intervalIntegral.integral_mono_on h ((sf_cont z W).intervalIntegrable _ _)
    ((continuous_id' : Continuous (fun t : ℝ => t)).intervalIntegrable _ _ (μ:=volume))
    (fun x hx => sf_le hz W (hr.trans hx.1))
  rw [integral_id] at hs
  have ha := intervalIntegral.integral_add_adjacent_intervals
    ((sf_cont z W).intervalIntegrable 0 r (μ:=volume))
    ((sf_cont z W).intervalIntegrable r R)
  unfold bill
  linarith

end PL01.Family.TwoQuery.Pattern
