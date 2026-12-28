import Papers.YarrowEdge
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

def c₀ (w b z h β u : ℝ) := m₀ w h u+u/lengthT z u*m₀ b (lengthT z u) β
def c₁ (w b z h β u : ℝ) := m₁ w h u+m₁ b (lengthT z u) β
def c₂ (w b z h β u : ℝ) := m₂ w h u+lengthT z u/u*m₂ b (lengthT z u) β
def cZ (w b z h β u : ℝ) := m₂ w h u+1/(u*lengthT z u)*m₀ b (lengthT z u) β
def cI (z β u : ℝ) := (1/z^2-lengthT z u*β)/u
def cJ (b z β u : ℝ) := Pattern.gap b (lengthT z u) β

variable {w β : ℝ}
namespace Joint
variable (J : Joint b w z β t)
include J

lemma zero₀ (h : ℝ) : HasDerivAt (c₀ w b z h β) 0 t := by
  have he := (hasDerivAt_id' t).div J.change (lengthT_pos J.height t).ne'
  convert! (bottom₀ J.width h t).add (he.mul J.outer₀) using 1
  simp only [J.arrive,same_m₀,mul_zero,zero_add,Pi.div_apply]
  have hh := J.pos
  field_simp
  ring
lemma zero₁ (h : ℝ) : HasDerivAt (c₁ w b z h β) 0 t := by
  convert! (bottom₁ J.width h t).add J.outer₁ using 1
  ring
lemma zero₂ (h : ℝ) : HasDerivAt (c₂ w b z h β) 0 t := by
  have he := J.change.div (hasDerivAt_id' t) J.point.ne'
  convert! (bottom₂ J.width h t).add (he.mul J.outer₂) using 1
  simp only [J.arrive,same_m₂,mul_zero,zero_add,Pi.div_apply]
  have hh := J.pos
  have ht := J.point
  field_simp
  ring
lemma zeroZ (h : ℝ) : HasDerivAt (cZ w b z h β) 0 t := by
  have he := (hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).mul J.change)
    (mul_pos J.point (lengthT_pos J.height t)).ne'
  convert! (bottom₂ J.width h t).add (he.mul J.outer₀) using 1
  simp only [Pi.div_apply,Pi.mul_apply,J.arrive,same_m₀,mul_zero,zero_add]
  have hh := J.pos
  have ht := J.point
  field_simp
  ring
lemma zeroI : HasDerivAt (cI z β) 0 t := by
  have he := ((J.change.mul_const β).const_sub (1/z^2)).div (hasDerivAt_id' t) J.point.ne'
  convert! he using 1
  have hb := J.pos
  rw [J.arrive,div_mul_cancel₀ _ hb.ne',← sq β,J.beta_sq]
  ring
lemma zeroJ : HasDerivAt (cJ b z β) 0 t := by
  have he := (gap_rate J.base J.pos β).comp_of_eq t J.change J.arrive.symm
  simpa only [same_m₀,zero_div,zero_mul] using! he
end Joint

end PL01.Family.TwoQuery.Slate.Boundary
