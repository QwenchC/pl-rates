import Papers.SpruceMidRate
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace JoinTwo
lemma bound : Gamma.mark∈Icc Delta.mark Gamma.mark := ⟨ordered.2.1.le,le_rfl⟩
lemma shapeGood : data.Good := at_mark.good (ordered.1.trans ordered.2.1)
  (JoinThree.crosses.after Gamma.atMark.inside bound.1)
lemma right : Beta.shape Gamma.mark=data.row false := by
  unfold Beta.shape Beta.Runs.common data Gamma.Runs.common
  rw [same]
lemma left : Gamma.shape Gamma.mark=data.row true := rfl
lemma scalar : (data.row false).inv=(data.row true).inv := by
  change data.y/data.k*data.s/data.z+data.γ/data.C=0*data.s/data.z+data.γ/data.C
  rw [edge_s,mul_zero,mul_zero]
lemma gain : (data.row false).qU=(data.row true).qU := by
  change data.y/data.k*data.L*data.alpha=1-data.x
  rw [edge,shapeGood.L_start edge_s,div_mul_cancel₀ _ hk.ne']
  linarith [shapeGood.cent]
lemma value : (Gamma.shape Gamma.mark).Q=(Beta.shape Gamma.mark).Q := by
  rw [left,right,Chart.Q,Chart.Q,gain,scalar]
lemma price : (Gamma.shape Gamma.mark).decay=(Beta.shape Gamma.mark).decay := by
  have ha := (Gamma.solve bound).1
  have hb := (Beta.solve (show Gamma.mark∈Icc Gamma.mark Beta.mark from
    ⟨le_rfl,ordered.2.2.1.le⟩)).1
  rw [ha.decay_energy,hb.decay_energy,value,left,right,scalar]
  rfl
end JoinTwo

end PL01.Family.TwoQuery.Slate
