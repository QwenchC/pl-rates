import Papers.OpalAHere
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
namespace Alpha

def reads (x : ℝ) := (atE path x).s
lemma reads_eq : reads=observe path (obs 17) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma reads_an (hx : x∈Icc (6387/16384:ℝ) (16384/16384)) : AnalyticAt ℝ reads x := by
  rw [reads_eq]
  exact Follows.analytic_obs (regular hx) (k:=.crosses)
    (List.getElem_mem (l:=tests) (n:=17) (by decide))

def readsep (x : ℝ) := (atE path x).sep
lemma readsep_eq : readsep=observe path (obs 18) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readsep_an (hx : x∈Icc (6387/16384:ℝ) (16384/16384)) : AnalyticAt ℝ readsep x := by
  rw [readsep_eq]
  exact Follows.analytic_obs (regular hx) (k:=.crosses)
    (List.getElem_mem (l:=tests) (n:=18) (by decide))

def readrate (x : ℝ) := (atE path x).rate
lemma readrate_eq : readrate=observe path (obs 12) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readrate_an (hx : x∈Icc (6387/16384:ℝ) (16384/16384)) : AnalyticAt ℝ readrate x := by
  rw [readrate_eq]
  exact Follows.analytic_obs (regular hx) (k:=.pos)
    (List.getElem_mem (l:=tests) (n:=12) (by decide))

lemma stepL_sign : readsep stepL.val<0 := by
  rw [readsep_eq]
  exact Pin.negative checked036.toTested (r:=stepL) (here036
    (by norm_num [Pin.val,stepL,mem_Icc])) stepSigns.1

lemma stepR_sign : 0<readsep stepR.val := by
  rw [readsep_eq]
  exact Pin.positive checked036.toTested (r:=stepR) (here036
    (by norm_num [Pin.val,stepR,mem_Icc])) stepSigns.2
end Alpha

end PL01.Family.TwoQuery.Slate
