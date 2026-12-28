import Papers.SpruceBranch
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}
structure SmoothData (F : ℝ → Chart) (s : ℝ) : Prop where
  value : AnalyticAt ℝ (fun u => (F u).Q) s
  step : AnalyticAt ℝ (fun u => (F u).d) s
  point : AnalyticAt ℝ (fun u => (F u).x) s
  big : AnalyticAt ℝ (fun u => (F u).R2) s
  small : AnalyticAt ℝ (fun u => (F u).r2) s

lemma SmoothData.regular (H : SmoothData F s) : Chart.Regular F s :=
  ⟨H.value.differentiableAt,H.step.differentiableAt,H.point.differentiableAt,
    H.big.differentiableAt,H.small.differentiableAt⟩

lemma Alpha.Data.score_eq (Z : Alpha.Data) : (Z.row false).Q=Z.score := by
  change Z.y/Z.k*Z.L*Z.alpha/(Z.y/Z.k*Z.s/Z.z+Z.γ/Z.C)=_
  rw [Alpha.Data.score,Alpha.Data.γ];ring_nf
lemma Gamma.score_eq (s : ℝ) : (shape s).Q=(atE path s).score := by
  let Z := Runs.common path s
  change (1-Z.x)/(0*Z.s/Z.z+Z.γ/Z.C)=(1-Z.x)/(Z.γ/Z.C)
  rw [zero_mul,zero_div,zero_add]
lemma Upper.Data.score_eq (Z : Upper.Data) : Z.row.Q=Z.e^4*Z.score := by
  change Z.e^2*Z.qU/(Z.iv/Z.e^2)=_
  rw [Z.expose_score,Upper.Data.namedscore,div_div_eq_mul_div]
  ring

end PL01.Family.TwoQuery.Slate
