import Papers.YarrowCombined
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

/-- Coordinates shared by the right hand path before either elimination of t. -/
structure Key where
  a : ℝ
  x : ℝ
  y : ℝ
  b : ℝ
  z : ℝ
  w : ℝ
  o : ℝ
  τ : ℝ
  β : ℝ
  r2 : ℝ
  R2 : ℝ
  S : ℝ

def project (X : Chart) : Key :=
  ⟨X.a,X.x,X.y,X.b,X.z,X.w,X.o,X.τ,X.β,X.r2,X.R2,X.S⟩

namespace Key
variable (D : Key)
def I₀ := c₀ D.w D.b D.z D.τ D.β
def I₁ := c₁ D.w D.b D.z D.τ D.β
def I₂ := c₂ D.w D.b D.z D.τ D.β
def IZ := cZ D.w D.b D.z D.τ D.β
def IJ := cJ D.b D.z D.β
def II := cI D.z D.β

def step (t : ℝ) := D.S-D.x+D.o*(D.τ*D.I₁ t-D.I₀ t)/D.a
def offer (t : ℝ) := D.r2/2-D.IJ t
def mass (t : ℝ) := D.o^2+D.x*D.o*D.II t
def yy (t : ℝ) :=
  let A := D.y/D.b^2
  let B := -D.x/D.b
  D.x*D.o*(A^2*D.I₂ t+2*A*B*D.I₁ t+B^2*D.I₀ t)
def zz (t : ℝ) := D.x*D.o*D.IZ t/D.z^2
def ry (t : ℝ) := D.y/D.b^2*D.I₁ t-D.x/D.b*D.I₀ t

def eq₀ (t : ℝ) := D.S-D.step t*D.x-D.b^2
def eq₂ (t : ℝ) := (D.a+D.R2)*(1-D.x)-(2*D.offer t-D.a*D.z^2)*D.mass t
def eq₃ (t : ℝ) := D.yy t-2*D.a*D.y^2
def eq₄ (t : ℝ) := D.zz t-D.a*D.z^2*D.mass t
def eq₅ (t : ℝ) := D.x*D.yy t/D.y^2+D.x*D.ry t/D.y-D.a*(D.step t+D.x)
def system (t : ℝ) : Point Gamma.cfg :=
  ![D.eq₀ t,0,D.eq₂ t,D.eq₃ t,D.eq₄ t,D.eq₅ t]
end Key

end PL01.Family.TwoQuery.Slate.Boundary
