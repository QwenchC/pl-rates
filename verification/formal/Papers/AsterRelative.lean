import Papers.AsterAttain
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

open Interp Planar
variable {G : Site Space} {Y : ℝ → Space}
lemma travel_rescale (ha : 0<a) (hr : 0≤r) (hg : G.rest=Planar.cost a r)
    (ht : Y r=G.y) (hs : fast a r Y) : Travel a G (fun t => Y (t*r)) := by
  have hn := (cost_nn ha r).trans_eq hg.symm
  have he : r=a*G.radius a := by
    rw [← radius_scale ha hn,rad,hg,Planar.cost,mul_div_cancel₀ _ (by positivity),sqrt_sq hr]
  refine ⟨hn,by rwa [one_mul],G.radius_nn _,?_⟩
  intro u hu t ht
  apply (hs _ ⟨mul_nonneg hu.1 hr,mul_le_of_le_one_left hr hu.2⟩ _
    ⟨mul_nonneg ht.1 hr,mul_le_of_le_one_left hr ht.2⟩).trans
  rw [← sub_mul,abs_mul,abs_of_nonneg hr,he]
  exact le_of_eq (by field_simp)
lemma slack_rescale (a R r h x y z w u v b : ℝ) (Y : ℝ → Space) (t : ℝ) (j : Fin 3) :
    Gauge.slack (table a R r h x y z w u v) (Planar.cost a b) (fun t => Y (t*b)) j t=
      Planar.cost a (t*b)-Planar.cut a R r h x y z w j (Y (t*b)) := by
  rw [Gauge.slack,← tableCut,plane,Site.test]
  simp only [zero_div,zero_mul,sub_zero]
  rw [Planar.cost,Planar.cost]
  ring
lemma table_probe (a R r d x y z w h β δ : ℝ) :
    Probes (table a R r (1+h) x y z w (-(1+h)-β*x-δ) (-β*y)) d β δ (h-d) 0 := by
  constructor
  · change (-(1+h)) • ax 0=(0:Space)-(1+d+(h-d)) • ax 0
    module
  change point (-(1+h)-β*x-δ) (-β*y) 0=(-(1+h)) • ax 0-β • (x • ax 0+y • ax 1)
    -δ • ax 0+(0:ℝ) • ax 0
  rw [point_axis];module

end PL01.Family.TwoQuery.Pattern
