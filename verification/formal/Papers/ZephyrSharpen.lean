import Papers.ZephyrValue
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}
variable {E : Patch (solo A)}
namespace Partner
variable (H : Partner D E) (G : D.Tested F)
include H G

lemma bounds {p : Pin} (h : p.central D=true) (he : (observe D E e).ok=true)
    (hp : V p.val=D.branch F p.val) :
    let b := A.massQ (p.bot D)
    let r := evaluate V e p.val
    (p.lo D (observe D E e):ℝ)≤b*r ∧ (b:ℝ)*r≤p.hi D (observe D E e) := by
  have hc := Pin.central_ok G h
  have hh := (Bool.and_eq_true_iff.mp h).1
  have hz : ‖(D.coord p.val:ℂ)‖<1 := by
    simpa using (show |D.coord p.val|<1 from hc.nh)
  have ht := H.sound G hz he
  have ha := ht.1
  rw [ht.2.2 (D.coord p.val) rfl,G.time_coord] at ha
  have hu : Domain A (D.coord p.val:ℂ) (Slate.extend (D.correction F (D.coord p.val))) :=
    ⟨hz.le,fun i _ => (norm_ext _ _).trans
      ((G.small_correction hz.le).trans (by norm_num))⟩
  have hd := ha.value_error hu (congrArg Complex.ofReal (Pin.coord (r:=p) G (of_decide_eq_true hh).1))
    (Pin.denom hh)
  dsimp only
  rw [Pin.lo,Pin.hi,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  simp only [evaluate,hp] at hd ⊢
  constructor <;> linarith [abs_le.mp hd]
end Partner
def testPos (p : Pin) (D : Patch A) (E : Patch (solo A)) (e : Expr) :=
  p.central D && (observe D E e).ok && decide (0<p.lo D (observe D E e))
def testNeg (p : Pin) (D : Patch A) (E : Patch (solo A)) (e : Expr) :=
  p.central D && (observe D E e).ok && decide (p.hi D (observe D E e)<0)
namespace Partner
variable (H : Partner D E) (G : D.Tested F)
include H G

lemma above {p : Pin} (h : testPos p D E e=true) (hp : V p.val=D.branch F p.val) :
    0<evaluate V e p.val := by
  simp only [testPos,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := (H.bounds G h.1.1 h.1.2 hp).1
  have hb := A.massQ_pos (Pin.denom (Bool.and_eq_true_iff.mp h.1.1).1)
  exact pos_of_mul_pos_right ((show (0:ℝ)<p.lo D (observe D E e) by exact_mod_cast h.2).trans_le ht) hb.le

lemma below {p : Pin} (h : testNeg p D E e=true) (hp : V p.val=D.branch F p.val) :
    evaluate V e p.val<0 := by
  simp only [testNeg,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := (H.bounds G h.1.1 h.1.2 hp).2
  have hb := A.massQ_pos (Pin.denom (Bool.and_eq_true_iff.mp h.1.1).1)
  exact neg_of_mul_neg_right (ht.trans_lt (show (p.hi D (observe D E e):ℝ)<0 by exact_mod_cast h.2)) hb.le
end Partner

end PL01.Family.TwoQuery.Slate.Profit
