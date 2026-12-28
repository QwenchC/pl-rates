import Papers.OpalBHere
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
namespace Beta

def readwide (x : ℝ) := (atE path x).wide
lemma readwide_eq : readwide=observe path (obs 15) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readwide_an (hx : x∈Icc (3694/16384:ℝ) (6390/16384)) : AnalyticAt ℝ readwide x := by
  rw [readwide_eq]
  exact Follows.analytic_obs (regular hx) (k:=.crosses)
    (List.getElem_mem (l:=tests) (n:=15) (by decide))

def readH (x : ℝ) := (atE path x).H
lemma readH_eq : readH=observe path (obs 16) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readH_an (hx : x∈Icc (3694/16384:ℝ) (6390/16384)) : AnalyticAt ℝ readH x := by
  rw [readH_eq]
  exact Follows.analytic_obs (regular hx) (k:=.falls)
    (List.getElem_mem (l:=tests) (n:=16) (by decide))

def readsep (x : ℝ) := (atE path x).sep
lemma readsep_eq : readsep=observe path (obs 17) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readsep_an (hx : x∈Icc (3694/16384:ℝ) (6390/16384)) : AnalyticAt ℝ readsep x := by
  rw [readsep_eq]
  exact Follows.analytic_obs (regular hx) (k:=.neg)
    (List.getElem_mem (l:=tests) (n:=17) (by decide))

def readrate (x : ℝ) := (atE path x).rate
lemma readrate_eq : readrate=observe path (obs 12) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readrate_an (hx : x∈Icc (3694/16384:ℝ) (6390/16384)) : AnalyticAt ℝ readrate x := by
  rw [readrate_eq]
  exact Follows.analytic_obs (regular hx) (k:=.pos)
    (List.getElem_mem (l:=tests) (n:=12) (by decide))

lemma firstL_sign : 0<readH firstL.val := by
  rw [readH_eq]
  exact Pin.positive checked057.toTested (r:=firstL) (here057
    (by norm_num [Pin.val,firstL,mem_Icc])) firstSigns.1

lemma firstR_sign : readH firstR.val<0 := by
  rw [readH_eq]
  exact Pin.negative checked057.toTested (r:=firstR) (here057
    (by norm_num [Pin.val,firstR,mem_Icc])) firstSigns.2
end Beta

end PL01.Family.TwoQuery.Slate
