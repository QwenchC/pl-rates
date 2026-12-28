import Papers.OpalDHere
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
namespace Delta

def readj (x : ℝ) := (atE path x).j
lemma readj_eq : readj=observe path (obs 20) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readj_an (hx : x∈Icc (-1/1024:ℝ) (115/1024)) : AnalyticAt ℝ readj x := by
  rw [readj_eq]
  exact Follows.analytic_obs (regular hx) (k:=.down)
    (List.getElem_mem (l:=tests) (n:=20) (by decide))

def readmon (x : ℝ) := (atE path x).mon
lemma readmon_eq : readmon=observe path (obs 18) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readmon_an (hx : x∈Icc (-1/1024:ℝ) (115/1024)) : AnalyticAt ℝ readmon x := by
  rw [readmon_eq]
  exact Follows.analytic_obs (regular hx) (k:=.up)
    (List.getElem_mem (l:=tests) (n:=18) (by decide))

def readfree (x : ℝ) := (atE path x).free
lemma readfree_eq : readfree=observe path (obs 19) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readfree_an (hx : x∈Icc (-1/1024:ℝ) (115/1024)) : AnalyticAt ℝ readfree x := by
  rw [readfree_eq]
  exact Follows.analytic_obs (regular hx) (k:=.up)
    (List.getElem_mem (l:=tests) (n:=19) (by decide))

def readsep (x : ℝ) := (atE path x).sep
lemma readsep_eq : readsep=observe path (obs 22) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readsep_an (hx : x∈Icc (-1/1024:ℝ) (115/1024)) : AnalyticAt ℝ readsep x := by
  rw [readsep_eq]
  exact Follows.analytic_obs (regular hx) (k:=.down)
    (List.getElem_mem (l:=tests) (n:=22) (by decide))

def readrate (x : ℝ) := (atE path x).rate
lemma readrate_eq : readrate=observe path (obs 17) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readrate_an (hx : x∈Icc (-1/1024:ℝ) (115/1024)) : AnalyticAt ℝ readrate x := by
  rw [readrate_eq]
  exact Follows.analytic_obs (regular hx) (k:=.pos)
    (List.getElem_mem (l:=tests) (n:=17) (by decide))

def readallow (x : ℝ) := (atE path x).allow
lemma readallow_eq : readallow=observe path (obs 23) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readallow_an (hx : x∈Icc (-1/1024:ℝ) (115/1024)) : AnalyticAt ℝ readallow x := by
  rw [readallow_eq]
  exact Follows.analytic_obs (regular hx) (k:=.posOrUp)
    (List.getElem_mem (l:=tests) (n:=23) (by decide))

lemma thirdL_sign : 0<readj thirdL.val := by
  rw [readj_eq]
  exact Pin.positive checked057.toTested (r:=thirdL) (here057
    (by norm_num [Pin.val,thirdL,mem_Icc])) thirdSigns.1

lemma thirdR_sign : readj thirdR.val<0 := by
  rw [readj_eq]
  exact Pin.negative checked057.toTested (r:=thirdR) (here057
    (by norm_num [Pin.val,thirdR,mem_Icc])) thirdSigns.2
end Delta

end PL01.Family.TwoQuery.Slate
