import Papers.OpalPin
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace Pin
variable {r : Pin} {V : ℝ → Point A}
lemma point_value (H : D.Tested F) (hf : V r.val=D.branch F r.val) :
    observe V e r.val=D.val F e (D.coord r.val) := by
  rw [observe,Patch.val,H.time_coord,hf];rfl
lemma positive (H : D.Tested F) (hf : V r.val=D.branch F r.val)
    (h : r.pos D e=true) : 0<observe V e r.val := by
  simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn := denom h.1.1
  have he := (bounds H h.1.1 h.1.2).1
  have hl : 0<(r.lo D (D.obs e):ℝ) := by exact_mod_cast h.2
  rw [point_value H hf]
  exact pos_of_mul_pos_right (hl.trans_le he) (A.massQ_pos hn).le
lemma negative (H : D.Tested F) (hf : V r.val=D.branch F r.val)
    (h : r.neg D e=true) : observe V e r.val<0 := by
  simp only [neg,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn := denom h.1.1
  have he := (bounds H h.1.1 h.1.2).2
  have hu : (r.hi D (D.obs e):ℝ)<0 := by exact_mod_cast h.2
  rw [point_value H hf]
  exact neg_of_mul_neg_right (he.trans_lt hu) (A.massQ_pos hn).le
end Pin

end PL01.Family.TwoQuery.Slate
