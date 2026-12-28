import Papers.OpalGHere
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
namespace Gamma

def readpost (x : ℝ) := (atE path x).post
lemma readpost_eq : readpost=observe path (obs 15) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readpost_an (hx : x∈Icc (1816/16384:ℝ) (3696/16384)) : AnalyticAt ℝ readpost x := by
  rw [readpost_eq]
  exact Follows.analytic_obs (regular hx) (k:=.crosses)
    (List.getElem_mem (l:=tests) (n:=15) (by decide))

def readnarrow (x : ℝ) := (atE path x).narrow
lemma readnarrow_eq : readnarrow=observe path (obs 16) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readnarrow_an (hx : x∈Icc (1816/16384:ℝ) (3696/16384)) : AnalyticAt ℝ readnarrow x := by
  rw [readnarrow_eq]
  exact Follows.analytic_obs (regular hx) (k:=.falls)
    (List.getElem_mem (l:=tests) (n:=16) (by decide))

def readsep (x : ℝ) := (atE path x).sep
lemma readsep_eq : readsep=observe path (obs 17) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readsep_an (hx : x∈Icc (1816/16384:ℝ) (3696/16384)) : AnalyticAt ℝ readsep x := by
  rw [readsep_eq]
  exact Follows.analytic_obs (regular hx) (k:=.neg)
    (List.getElem_mem (l:=tests) (n:=17) (by decide))

def readrate (x : ℝ) := (atE path x).rate
lemma readrate_eq : readrate=observe path (obs 12) := by
  unfold observe Expr.real
  rw [← numeric_eq]
  rfl
lemma readrate_an (hx : x∈Icc (1816/16384:ℝ) (3696/16384)) : AnalyticAt ℝ readrate x := by
  rw [readrate_eq]
  exact Follows.analytic_obs (regular hx) (k:=.pos)
    (List.getElem_mem (l:=tests) (n:=12) (by decide))

lemma secondL_sign : 0<readnarrow secondL.val := by
  rw [readnarrow_eq]
  exact Pin.positive checked104.toTested (r:=secondL) (here104
    (by norm_num [Pin.val,secondL,mem_Icc])) secondSigns.1

lemma secondR_sign : readnarrow secondR.val<0 := by
  rw [readnarrow_eq]
  exact Pin.negative checked104.toTested (r:=secondR) (here104
    (by norm_num [Pin.val,secondR,mem_Icc])) secondSigns.2
end Gamma

end PL01.Family.TwoQuery.Slate
