import Papers.CedarGlue
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
variable {D E : Patch A} {F : System} {P : List Rule} {x y b : ℝ}
variable {v : ℝ → Point A} {e : Expr}

def observe (v : ℝ → Point A) (e : Expr) (t : ℝ) := e.real (args t (v t))
lemma Test.scale {f g : ℝ → ℝ} {k : Test} (h : k.fact f s)
    (hv : g x=f s) (hd : deriv g x=deriv f s*b) (hb : 0<b) :
    k.fact g x := by
  have hu := mul_pos_iff_of_pos_right hb (a:=deriv f s)
  have hl : deriv f s*b<0 ↔ deriv f s<0 := by
    constructor
    · intro he;by_contra! h'; exact (not_lt.mpr (mul_nonneg h' hb.le)) he
    exact fun he => mul_neg_of_neg_of_pos he hb
  cases k <;> simp only [fact,hv,hd,hu,hl] at * <;> assumption

lemma Patch.Tested.factor {D : Patch A} (H : D.Tested F)
    (hx : D.core x) (hv : v =ᶠ[𝓝 x] D.branch F) (he : (D.obs e).ok=true) :
    Slate.observe v e x=D.val F e (D.coord x) ∧
    HasDerivAt (Slate.observe v e) (deriv (D.val F e) (D.coord x)*(1/D.span)) x := by
  have h : Slate.observe v e =ᶠ[𝓝 x] D.val F e ∘ D.coord := by
    filter_upwards [hv] with t ht
    rw [Slate.observe,Function.comp_apply,Patch.val,H.time_coord,ht];rfl
  have ht : HasDerivAt D.coord (1/D.span) x :=
    ((hasDerivAt_id' x).sub_const D.center).div_const D.span
  have hf := (H.derivAt he (show |D.coord x|<1 from hx.nh)).differentiableAt.hasDerivAt
  exact ⟨h.self_of_nhds,(hf.comp x ht).congr_of_eventuallyEq h⟩

lemma Follows.test (H : Follows A F P v x) {k : Test} (hr : (⟨e,k⟩ : Rule)∈P) :
    k.fact (Slate.observe v e) x := by
  obtain ⟨D,hD,hx,hv⟩ := H
  have hc : k.run A (D.obs e)=true := hD.rule _ hr
  have hf := hD.factor hx hv (Test.valid hc)
  exact Test.scale (Test.sound hD.toTested hc hx) hf.1 hf.2.deriv (one_div_pos.mpr hD.span_pos)
lemma Follows.diff (H : Follows A F P v x) {k : Test} (hr : (⟨e,k⟩ : Rule)∈P) :
    DifferentiableAt ℝ (Slate.observe v e) x := by
  obtain ⟨D,hD,hx,hv⟩ := H
  have hc : k.run A (D.obs e)=true := hD.rule _ hr
  exact (hD.factor hx hv (Test.valid hc)).2.differentiableAt

end PL01.Family.TwoQuery.Slate
