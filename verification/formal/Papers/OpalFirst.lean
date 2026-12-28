import Papers.OpalPlace1
import Papers.ElmAlphaFit
import Papers.ElmBetaFit
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace JoinOne
lemma at_mark : Beta.Runs Beta.path Beta.mark := Beta.regular Beta.atMark.inside
lemma mapped : Alpha.system.real Alpha.cfg.n Beta.mark (Beta.path Beta.mark)=0 := by
  funext i
  change Fin 6 at i
  change Expr.eval exactR _ (Alpha.system i.val)=0
  rw [← numeric_eq]
  fin_cases i
  · exact at_mark.eq0
  · exact Beta.vanishes
  · exact at_mark.eq2
  · exact at_mark.eq3
  · exact at_mark.eq4
  · exact at_mark.eq5
theorem same : Beta.path Beta.mark=Alpha.path Beta.mark := identify mapped
lemma vanished : Alpha.reads Beta.mark=0 := by
  rw [Alpha.reads,Alpha.atE,← same]
  exact at_mark.eq1
theorem crosses : Switch Alpha.reads (6387/16384) (16384/16384) Beta.mark :=
  Alpha.s_oneWay.switch (by
    have h := in_right
    norm_num [mem_Icc,Pin.val,firstL,firstR] at *
    constructor <;> linarith) vanished
end JoinOne

end PL01.Family.TwoQuery.Slate
