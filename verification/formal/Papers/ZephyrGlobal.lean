import Papers.ZephyrSigns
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

variable {k : Test}
lemma moves (hx : D.core x) (hv : V =ᶠ[𝓝 x] D.branch F)
    (h : (observe D E e).ok=true) :
    evaluate V e x=normVal D F e (D.coord x) ∧
    HasDerivAt (evaluate V e) (deriv (normVal D F e) (D.coord x)*(1/D.span)) x := by
  have he : evaluate V e =ᶠ[𝓝 x] normVal D F e ∘ D.coord := by
    filter_upwards [hv] with t ht
    rw [Function.comp_apply,normVal,G.time_coord]
    simp only [evaluate,ht]
  have hd : HasDerivAt D.coord (1/D.span) x :=
    ((hasDerivAt_id' x).sub_const D.center).div_const D.span
  have hi := (H.realDeriv G h hx.nh).differentiableAt.hasDerivAt
  exact ⟨he.self_of_nhds,(hi.comp x hd).congr_of_eventuallyEq he⟩

lemma verdict (hx : D.core x) (hv : V =ᶠ[𝓝 x] D.branch F)
    (h : k.run A (observe D E e)=true) :
    DifferentiableAt ℝ (evaluate V e) x ∧ k.fact (evaluate V e) x := by
  have hf := H.moves G hx hv (Test.valid h)
  exact ⟨hf.2.differentiableAt,Test.scale (H.check G h hx) hf.1 hf.2.deriv (one_div_pos.mpr G.span_pos)⟩
end Partner

def confirms (D : Patch A) (E : Patch (solo A)) (e : Expr) (k : Test) :=
  E.test scalar && k.run A (observe D E e)
def Passed (e : Expr) (k : Test) (F : System) (P : List Rule) (x : ℝ) (y : Point A) :=
  ∀ V : ℝ → Point A,Follows A F P V x → V x=y →
    DifferentiableAt ℝ (evaluate V e) x ∧ k.fact (evaluate V e) x

lemma cell {E : Patch (solo A)} {k : Test} (S : (solo A).Small)
    (G : Verified D F P) (he : D.mid=E.mid) (hw : D.width=E.width)
    (h : confirms D E e k=true) :
    Plane.Sweep F P (Passed e k F P) D D := by
  rw [confirms,Bool.and_eq_true] at h
  have H : Partner D E := ⟨⟨S,h.1⟩,he,hw⟩
  apply Plane.Sweep.cell G
  intro s hs V hv hh
  have hc : D.core (D.time s) := by rwa [Patch.core,G.coord_time]
  have hj : V (D.time s)=D.branch F (D.time s) := by rwa [Patch.branch,G.coord_time]
  exact H.verdict G.toTested hc (Plane.agree_at G.toTested hv hc hj) h.2

end PL01.Family.TwoQuery.Slate.Profit
