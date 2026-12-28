import Papers.CedarDAll
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

namespace Delta
lemma units : cfg.unit=2^128 := by decide +kernel
lemma first : patch000.left= -1/1024 := by
  have hl : patch000.mid=0 := by decide +kernel
  have hw : patch000.width=2^119 := by decide +kernel
  rw [Patch.left,Patch.time,Patch.center,Patch.span,Grid.real,Grid.real,units,hl,hw]
  norm_num
lemma last : patch057.right=115/1024 := by
  have hl : patch057.mid=57*2^119 := by decide +kernel
  have hw : patch057.width=2^119 := by decide +kernel
  rw [Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,Grid.real,units,hl,hw]
  norm_num

theorem interval : FamilyOn cfg system tests (-1/1024) (115/1024) := by
  rw [← first,← last]
  exact covered
end Delta

end PL01.Family.TwoQuery.Slate
