import Papers.CedarAnalytic
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

def number (n : ℕ) : ℝ := if n=0 then 0 else if n=1 then 1 else n
lemma number_eq (n : ℕ) : number n=n := by unfold number;split_ifs <;> simp_all
def numeric : Ops ℝ :=
  {exactR with c := fun n d => if d=1 then number n else number n/number d}
lemma numeric_eq : numeric=exactR := by
  have h : (fun n d : ℕ => if d=1 then number n else number n/number d)=(fun n d : ℕ => (n:ℝ)/d) := by
    funext n d
    simp only [number_eq]
    split
    next hd => simp [hd]
    rfl
  rw [numeric,h]
  rfl

lemma Follows.entry {v : ℝ → Point A} {F : System} {P : List Rule} (H : Follows A F P v s)
    (i : Fin A.n) : Expr.eval numeric (args s (v s)) (F i.val)=0 := by
  rw [numeric_eq]
  exact congrFun H.satisfies i

lemma Follows.verdict {v : ℝ → Point A} {F : System} {P : List Rule} (H : Follows A F P v s)
    {e : Expr} {k : Test} (h : (⟨e,k⟩ : Rule)∈P) :
    k.fact (fun x => Expr.eval numeric (args x (v x)) e) s := by
  rw [numeric_eq]
  exact H.test h

end PL01.Family.TwoQuery.Slate
