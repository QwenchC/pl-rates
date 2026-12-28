import Papers.RaftResult
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
open PL01.Family.TwoQuery.Dual
open Interp Planar
variable {a b c d e f h k l m p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {P T : Law a} {g : Data Space} {i : Fin 3}
variable {X Y : Fit}

def volumeRate (P : Law a) := ∫ t,P.ω t ∂timeMeasure

lemma rest_gain {U : ℝ → Space} (h : Speed R U) (ha : 0<a)
    (hr : a*R^2/2=A+B) (P : Law a) (g : Data Space) :
    - (∫ t,P.rest g A U t ∂timeMeasure)≤B*volumeRate P := by
  have hp := integral_nonneg_of_ae (P.rest_pos g h ha hr)
  have he : P.rest g (A+B) U=(fun t => P.rest g A U t+P.ω t*B) := by
    funext t;rw [Gauge.rest,Gauge.rest];ring
  rw [he,integral_add (P.rest_int g h A) (P.omega_int.mul_const B),integral_mul_const] at hp
  unfold volumeRate
  linarith

theorem variation {U : ℝ → Space} (P : Law a) (ha : 0<a) (hb : 0<b)
    (h : Travel b (g i) U)
    (hl : ∀ t∈Icc (0:ℝ) 1,∀ j,0≤Gauge.slack g (g i).rest U j t) :
    P.bill g (g i).rest (g i).y≤(a/b-1)*(g i).rest*volumeRate P := by
  have hr : a*(g i).radius b^2/2=(g i).rest+(a/b-1)*(g i).rest := by
    have he := Site.height hb h.nn
    field_simp
    linear_combination (norm:=ring) 2*a*he
  have hw : 0≤P.walls g (g i).rest U := by
    simpa using P.margin g (fun _ => 0) hl h.speed
  rw [← h.tip,P.statement g h.speed]
  linarith [rest_gain h.speed ha hr P g]

end PL01.Family.TwoQuery.Pattern
