import Papers.FlaxStart
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data
variable (Y : Data)

lemma Wsq : Y.W^2=1/(1+Y.k^2) := by
  rw [Data.W,Real.sq_sqrt (one_div_nonneg.mpr (add_nonneg zero_le_one (mul_self_nonneg _)) : 0≤1/(1+Y.k*Y.k)),sq]
lemma W_inv : 1/Y.W^2=1+Y.k^2 := by rw [Y.Wsq,one_div_one_div]
lemma totalRf : Y.Fr=Y.z*turnI Y.e Y.W Y.gapK Y.zK Y.Kr Y.R2 := by
  have h₀ : Y.term211=Y.zK*Y.zK := by
    rw [Data.zK,Y.Wsq,sq]
    rfl
  have h₁ : Y.term215=Y.e*Y.zK*(Y.e*Y.zK) := by
    rw [Data.zK,Y.Wsq,sq]
    rfl
  have h₂ : Y.term219=Y.W*(Y.gapK*Y.zK) := by
    rw [Data.zK,Y.Wsq,sq]
    rfl
  have h₃ : Y.term217=(Y.e*Y.W)*(Y.zK*Y.term211)*realPhi 1 Y.term215 := by
    rw [Data.zK,Y.Wsq,sq]
    rfl
  rw [Data.Fr,h₃,h₀,h₁,h₂,turnI,sq (Y.e*Y.zK)]
  ring
lemma totalF : Y.F=Y.z*turnI Y.e (√Y.W2) Y.gapU Y.zU Y.K Y.R2 := by
  change 1/2*(Y.z*((Y.e*√Y.W2)*(Y.zU*(Y.zU*Y.zU))*
    realPhi 1 (Y.e*Y.zU*(Y.e*Y.zU))+Y.R2*(Y.K*(√Y.W2*(Y.gapU*Y.zU)))))=_
  rw [turnI,sq (Y.e*Y.zU)]
  ring
lemma totalI : Y.I=turnI Y.e Y.w Y.D Y.z0 Y.t Y.r2 := by
  rw [Data.I,turnI,sq (Y.e*Y.z0)];ring
lemma totalA : Y.angle=turnA Y.e Y.w Y.z0 := by
  rw [Data.angle,turnA,sq]
end Delta.Data

end PL01.Family.TwoQuery.Slate
