import Papers.AsterActive
import Papers.AsterAdd
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma stream_work (H : Sector v h k) (c : ℝ) (D Z : Vec) (i : Fin 3) :
    area (reach v h) (reach v k) (energy (stream v c D Z) i)=
      2*c*(D i*m₂ v h k+Z i*m₁ v h k) := by
  have he : energy (stream v c D Z) i=
      fun t => 2*c*(D i*(t^2/cap v t)+Z i*t) := by
    funext t
    rw [energy,stream]
    ring
  rw [area,he,intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (H.second_int.const_mul _) ((continuous_id'.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,H.second_eq,Sector.first_eq]

lemma density_area (H : Sector v h k) (c : ℝ) :
    area (reach v h) (reach v k) (densityV v c)=c*angle v h k := by
  have he : densityV v c=fun t => c*(1/cap v t) := by funext t;rw [densityV];ring
  rw [area,he,intervalIntegral.integral_const_mul,H.inv_eq]

lemma stream_fee (H : Sector v h k) (hd : ∑ i,D i=1/v^2) (c : ℝ) (Z : Vec) :
    fee (reach v h) (reach v k) (stream v c D Z) (densityV v c)=
    c*(reach v k^2*((∑ i,Z i)-k)-reach v h^2*((∑ i,Z i)-h)) := by
  simp only [fee,stream_work H,density_area H,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_mul,hd]
  rw [m₂,m₀,m₁]
  have hv := H.pos
  field_simp
  ring

lemma stream_load (hv : 0<v) (ht : 0< t) (hd : ∑ i,D i=1/v^2) (c : ℝ) (Z : Vec) :
    loadAt (stream v c D Z) (densityV v c) (reach v t)=
      c*reach v t^2*((∑ i,Z i)-t) := by
  rw [loadAt,density_tip hv ht.le]
  simp only [stream_tip hv ht,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,hd]
  have hr := reach_pos hv t
  rw [show reach v t*(c/(reach v t*t))=c/t by field_simp,reach_sq hv]
  field_simp
  ring

lemma Active.telescope (H : Active v h k) (hd : ∑ i,D i=1/v^2) (c : ℝ) (Z : Vec) :
    fee (reach v h) (reach v k) (stream v c D Z) (densityV v c)=
      loadAt (stream v c D Z) (densityV v c) (reach v k)-
      loadAt (stream v c D Z) (densityV v c) (reach v h) := by
  rw [stream_fee H.toSector hd,stream_load H.pos H.first hd,stream_load H.pos H.last hd]
  ring

end PL01.Family.TwoQuery.Pattern
