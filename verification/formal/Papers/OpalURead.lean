import Papers.OpalUHere
import Papers.OpalPins
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
namespace Upper

def readsep (x : ℝ) := (atE path x).sep
lemma readsep_eq : readsep=observe path (obs 18) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readsep_an (hx : x∈Icc (-1/256:ℝ) (129/256)) : AnalyticAt ℝ readsep x := by
  rw [readsep_eq]
  exact Follows.analytic_obs (regular hx) (k:=.posOrUp)
    (List.getElem_mem (l:=tests) (n:=18) (by decide))

def readtrend (x : ℝ) := (atE path x).trend
lemma readtrend_eq : readtrend=observe path (obs 17) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readtrend_an (hx : x∈Icc (-1/256:ℝ) (129/256)) : AnalyticAt ℝ readtrend x := by
  rw [readtrend_eq]
  exact Follows.analytic_obs (regular hx) (k:=.up)
    (List.getElem_mem (l:=tests) (n:=17) (by decide))

def readrate1 (x : ℝ) := (atE path x).rate1
lemma readrate1_eq : readrate1=observe path (obs 15) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readrate1_an (hx : x∈Icc (-1/256:ℝ) (129/256)) : AnalyticAt ℝ readrate1 x := by
  rw [readrate1_eq]
  exact Follows.analytic_obs (regular hx) (k:=.pos)
    (List.getElem_mem (l:=tests) (n:=15) (by decide))
end Upper

end PL01.Family.TwoQuery.Slate
