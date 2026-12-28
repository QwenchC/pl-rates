import Papers.ZephyrRoot
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

variable {E : Patch (solo A)}
def addRoot {R : Type} (v : ℕ → R) (b : R) (i : ℕ) := if i=7 then b else v i
def charge (E : Patch (solo A)) :=
  (A.base (E.pred 0) 0).enlarge E.delta true
def observe (D : Patch A) (E : Patch (solo A)) (e : Expr) :=
  e.check A D.hints (addRoot D.input (charge E))
def evaluate (v : ℝ → Point A) (e : Expr) (x : ℝ) :=
  Expr.eval numeric (addRoot (args x (v x)) (baseline x)) e
def analytic (D : Patch A) (F : System) (E : Patch (solo A)) (e : Expr) (x : ℂ) :=
  e.curve D.hints (addRoot (args (D.localTime x) (D.analyticRoot F x))
    (E.analyticRoot scalar x (zero A)))

namespace Partner
variable (H : Partner D E)
include H

lemma supply {L : Frame A} (he : L.z=L.t) (hz : ‖L.t‖<1)
    (hr : L.real → L.t=(s:ℂ)) :
    Link L (charge E) (fun z => E.analyticRoot scalar z (zero A)) (baseline (D.time s)) := by
  intro h
  have hb := L.predict (E.pred 0) (M:=id) (t:=s) he.symm differentiableAt_id
    (fun h₀ => he.trans (hr h₀))
  have ht : (A.base (E.pred 0) 0).ok=true := by simpa [charge,Jet.enlarge] using h
  refine ⟨(hb ht).1.enlarge ?_ true,?_,?_⟩
  · show (A.unit:ℝ)*‖E.analyticRoot scalar L.t (zero A)-A.predict (E.pred 0) L.t‖≤E.delta
    change (A.unit:ℝ)*‖(E.main L.t (zero A)+E.r*E.correction scalar L.t (zero A))-
      E.main L.t (zero A)‖≤E.delta
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H.verified.radius_pos,
      ← mul_assoc,show A.unit*E.r=(E.delta:ℝ) from mul_div_cancel₀ _ A.up_real.ne']
    exact mul_le_of_le_one_right (by positivity)
      ((norm_le_pi_norm _ _).trans ((H.verified.small_correction hz.le).trans (by norm_num)))
  · exact differentiableAt_pi.mp (H.verified.analytic hz).differentiableAt _
  intro hl
  have hs : |s|≤1 := by rw [hr hl] at hz;simpa using hz.le
  change E.analyticRoot scalar L.t (zero A)=_
  rw [hr hl,H.verified.real hs,lift,H.matching hs]
end Partner

end PL01.Family.TwoQuery.Slate.Profit
