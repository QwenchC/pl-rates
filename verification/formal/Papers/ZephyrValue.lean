import Papers.ZephyrIndicator
import Papers.ZephyrDGroup
import Papers.ZephyrGGroup
import Papers.ZephyrBGroup
import Papers.ZephyrAGroup
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}
def raw (x C y qU inv R2 b : ℝ) :=
  (qU+C*inv+2*(y*y))*(x*x+1+b*(x*x*b))-((x*x+R2)*(qU*4*(1+b*b)))

lemma raw_eq {X : Chart} (h : X.a=x^2) (z : ℝ) :
    raw x X.C X.y X.qU X.inv X.R2 z=gauge X z := by
  rw [raw,gauge,h];ring

namespace Delta
def price := evaluate Slate.Delta.path indicator
lemma price_eq (x : ℝ) : price x=gauge (Slate.Delta.shape x) (baseline x) := by
  let Y := Slate.Delta.atE Slate.Delta.path x
  change raw x Y.C Y.y (1-Y.x) Y.inv Y.R2 (baseline x)=_
  exact raw_eq (X:=Slate.Delta.shape x) rfl _
end Delta

namespace Gamma
def price := evaluate Slate.Gamma.path indicator
lemma price_eq (x : ℝ) : price x=gauge (Slate.Gamma.shape x) (baseline x) := by
  let Y := Slate.Gamma.Runs.common Slate.Gamma.path x
  change raw x Y.C Y.y (1-Y.x) (Y.γ/Y.C) Y.R2 (baseline x)=_
  refine Eq.trans ?_ (raw_eq (X:=Slate.Gamma.shape x) rfl (baseline x))
  change raw x Y.C Y.y (1-Y.x) (Y.γ/Y.C) Y.R2 (baseline x)=
      raw x Y.C Y.y (1-Y.x) (0*Y.s/Y.z+Y.γ/Y.C) Y.R2 (baseline x)
  rw [zero_mul,zero_div,zero_add]
end Gamma

namespace Beta
def price := evaluate Slate.Beta.path indicator
lemma price_eq (x : ℝ) : price x=gauge (Slate.Beta.shape x) (baseline x) := by
  let Y := Slate.Beta.Runs.common Slate.Beta.path x
  change raw x Y.C Y.y (Y.alpha*(Y.L*(Y.y/Y.k))) (Y.s*(Y.y/Y.k)/Y.z+Y.γ/Y.C) Y.R2 (baseline x)=_
  refine Eq.trans ?_ (raw_eq (X:=Slate.Beta.shape x) rfl (baseline x))
  change raw x Y.C Y.y (Y.alpha*(Y.L*(Y.y/Y.k))) (Y.s*(Y.y/Y.k)/Y.z+Y.γ/Y.C) Y.R2 (baseline x)=
      raw x Y.C Y.y (Y.y/Y.k*Y.L*Y.alpha) (Y.y/Y.k*Y.s/Y.z+Y.γ/Y.C) Y.R2 (baseline x)
  rw [mul_comm Y.s,show Y.alpha*(Y.L*(Y.y/Y.k))=Y.y/Y.k*Y.L*Y.alpha by ring]
end Beta

namespace Alpha
def price := evaluate Slate.Alpha.path indicator
lemma price_eq (x : ℝ) : price x=gauge (Slate.Alpha.shape x) (baseline x) := by
  let Y := Slate.Alpha.atE Slate.Alpha.path x
  change raw x Y.C Y.y (Y.alpha*(Y.L*(Y.y/Y.k))) (Y.s*(Y.y/Y.k)/Y.z+Y.γ/Y.C) Y.R2 (baseline x)=_
  refine Eq.trans ?_ (raw_eq (X:=Slate.Alpha.shape x) rfl (baseline x))
  change raw x Y.C Y.y (Y.alpha*(Y.L*(Y.y/Y.k))) (Y.s*(Y.y/Y.k)/Y.z+Y.γ/Y.C) Y.R2 (baseline x)=
      raw x Y.C Y.y (Y.y/Y.k*Y.L*Y.alpha) (Y.y/Y.k*Y.s/Y.z+Y.γ/Y.C) Y.R2 (baseline x)
  rw [mul_comm Y.s,show Y.alpha*(Y.L*(Y.y/Y.k))=Y.y/Y.k*Y.L*Y.alpha by ring]
end Alpha

end PL01.Family.TwoQuery.Slate.Profit
