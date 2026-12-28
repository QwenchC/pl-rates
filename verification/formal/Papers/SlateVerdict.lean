import Papers.SlateReal
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

def Grid.provePos (A : Grid) (X : Jet) : Bool := X.ok && decide (0<A.positive X)
def Grid.proveNeg (A : Grid) (X : Jet) : Bool := X.ok && decide (0<A.negative X)
def Patch.obs (D : Patch A) (e : Expr) := e.check A D.hints D.input

namespace Patch.Tested
variable {D : Patch A} {F : System} (H : D.Tested F)
include H

lemma observe (e : Expr) (hs : |s|≤1) :
    let v := D.cReal F s
    let V := inst H.size (real_norm hs) ((H.near hs).trans (by norm_num : (1:ℝ)/8≤1)) s v
    Link V.atPoint (D.obs e)
      (fun _ => e.curve D.hints (args (D.localTime s) (D.point s (lift v))))
      (e.real (args (D.time s) (D.root F s))) := by
  intro v V
  exact e.link D.hints (V.input D)
lemma positive_value (e : Expr) (h : A.provePos (D.obs e)=true) (hs : |s|≤1) :
    0<e.real (args (D.time s) (D.root F s)) := by
  simp only [Grid.provePos,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := H.observe e hs
  exact he.positive h.1 h.2 ⟨rfl,rfl⟩
lemma negative_value (e : Expr) (h : A.proveNeg (D.obs e)=true) (hs : |s|≤1) :
    e.real (args (D.time s) (D.root F s))<0 := by
  simp only [Grid.proveNeg,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := H.observe e hs
  exact he.negative h.1 h.2 ⟨rfl,rfl⟩
lemma observe_complex (e : Expr) (h : (D.obs e).ok=true) (hz : ‖z‖<1) :
    DifferentiableAt ℂ (fun t => e.curve D.hints (args (D.localTime t) (D.analyticRoot F t))) z ∧
    ‖e.curve D.hints (args (D.localTime z) (D.analyticRoot F z))‖≤A.real (A.total (D.obs e)) := by
  have hc : DifferentiableAt ℂ (D.correction F) z := (H.tube.analytic hz).differentiableAt
  let V : Visit A := ⟨H.size,z,id,D.correction F,0,0,hz.le,
    (H.small_correction hz.le).trans (by norm_num),differentiableAt_id,hc⟩
  have he := e.link D.hints (V.input D) h
  exact ⟨he.2.1,(le_div_iff₀' A.up_real).mpr (he.1.bound V.atPoint.dom)⟩
end Patch.Tested

end PL01.Family.TwoQuery.Slate
