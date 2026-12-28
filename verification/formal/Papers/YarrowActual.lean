import Papers.YarrowPartial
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
variable (D : Key)

lemma step_eq (hz : 0<D.z) (t : ℝ) :
    D.step t=D.S-D.x+
      j₀ D.o D.w D.τ t D.b (lengthT D.z t) D.β/D.a := by
  rw [step,I₀,I₁,c₀,c₁,j₀,Chart.Frame.gap_formula (lengthT_pos hz t),sag_eq]
  ring
lemma price_eq (t : ℝ) : D.offer t=D.r2/2-j₂ D.b (lengthT D.z t) D.β := rfl
lemma mass_eq (t : ℝ) : D.mass t=
    D.o^2+D.x*D.o/t*(1/D.z^2-lengthT D.z t*D.β) := by
  rw [mass,II,cI];ring
lemma ry_eq (t : ℝ) : D.ry t=Ry D.x D.y D.b D.w t D.τ (lengthT D.z t) D.β := rfl
lemma yy_eq (ht : 0< t) (hz : 0<D.z) :
    D.yy t=Ryy (D.x*D.o/t) D.x D.y D.b D.w t D.τ (lengthT D.z t) D.β := by
  have hl := lengthT_pos hz t
  simp only [yy,I₀,I₁,I₂,c₀,c₁,c₂,Ryy,quad]
  field_simp
  ring
lemma zz_eq (ht : 0< t) (hz : 0<D.z) :
    D.zz t=Rzz (D.x*D.o/t) D.z D.b D.w t D.τ (lengthT D.z t) D.β := by
  have hl := lengthT_pos hz t
  rw [zz,IZ,cZ,Rzz]
  field_simp
end Key

end PL01.Family.TwoQuery.Slate.Boundary
