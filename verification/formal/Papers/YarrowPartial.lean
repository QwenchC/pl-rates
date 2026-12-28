import Papers.YarrowRows
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

namespace Key
variable {D : Key} (J : Joint D.b D.w D.z D.β t)
include J
lemma step_rate : HasDerivAt D.step 0 t := by
  have h := ((J.zero₁ D.τ).const_mul D.τ).sub (J.zero₀ D.τ)
  simpa only [mul_zero,sub_zero,zero_div] using! (((h.const_mul D.o).div_const D.a).const_add (D.S-D.x))
lemma offer_rate : HasDerivAt D.offer 0 t := by
  simpa using! J.zeroJ.const_sub (D.r2/2)
lemma mass_rate : HasDerivAt D.mass 0 t := by
  simpa only [mul_zero] using! ((J.zeroI.const_mul (D.x*D.o)).const_add (D.o^2))
lemma yy_rate : HasDerivAt D.yy 0 t := by
  let A := D.y/D.b^2
  let B := -D.x/D.b
  have h := ((J.zero₂ D.τ).const_mul (A^2)).add ((J.zero₁ D.τ).const_mul (2*A*B))
  simpa using! ((h.add ((J.zero₀ D.τ).const_mul (B^2))).const_mul (D.x*D.o))
lemma zz_rate : HasDerivAt D.zz 0 t := by
  simpa using! (((J.zeroZ D.τ).const_mul (D.x*D.o)).div_const (D.z^2))
lemma ry_rate : HasDerivAt D.ry 0 t := by
  simpa using! (((J.zero₁ D.τ).const_mul (D.y/D.b^2)).sub ((J.zero₀ D.τ).const_mul (D.x/D.b)))

lemma fixed : HasDerivAt D.system 0 t := by
  rw [hasDerivAt_pi]
  intro i
  change Fin 6 at i
  fin_cases i
  · change HasDerivAt D.eq₀ 0 t
    simpa only [zero_mul,neg_zero] using! ((((step_rate J).mul_const D.x).const_sub D.S).sub_const (D.b^2))
  · exact hasDerivAt_const _ _
  · change HasDerivAt D.eq₂ 0 t
    have h := ((offer_rate J).const_mul 2).sub_const (D.a*D.z^2)
    simpa using! ((h.mul (mass_rate J)).const_sub ((D.a+D.R2)*(1-D.x)))
  · change HasDerivAt D.eq₃ 0 t
    exact (yy_rate J).sub_const _
  · change HasDerivAt D.eq₄ 0 t
    simpa using! ((zz_rate J).sub ((mass_rate J).const_mul (D.a*D.z^2)))
  change HasDerivAt D.eq₅ 0 t
  have h := (((yy_rate J).const_mul D.x).div_const (D.y^2)).add
    (((ry_rate J).const_mul D.x).div_const D.y)
  simpa using! h.sub (((step_rate J).add_const D.x).const_mul D.a)
end Key

end PL01.Family.TwoQuery.Slate.Boundary
