import Papers.YarrowAngle
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

structure Joint (b w z β t : ℝ) : Prop where
  base : 0<b
  width : 0<w
  height : 0<z
  point : 0< t
  inverse : 1/w^2=1/b^2+1/z^2
  arrive : lengthT z t=β

variable {w β : ℝ}
namespace Joint
variable (J : Joint b w z β t)
include J

lemma pos : 0<β := J.arrive ▸ lengthT_pos J.height t
lemma beta_sq : β^2=t^2+1/z^2 := J.arrive ▸ lengthT_sq z t
lemma corner : Pattern.reach b β=Pattern.reach w t := by
  apply reach_eq J.base (reach_pos J.width t)
  rw [reach_sq J.width,one_div_one_div,J.inverse,J.beta_sq];ring
lemma change : HasDerivAt (lengthT z) (t/β) t := by
  have ht := J.point
  have hz := J.height
  have he := ((hasDerivAt_id' t).pow 2).add_const (1/z^2)
  have h := he.sqrt (show t^2+1/z^2≠0 by positivity)
  rw [← J.arrive]
  convert! h using 1
  simp only [Pi.pow_apply,lengthT]
  ring_nf

omit J in
lemma flip₀ (v h k : ℝ) : m₀ v h k= -m₀ v k h := by
  rw [m₀,m₀,Pattern.angle,Pattern.angle];ring
omit J in
lemma flip₁ (v h k : ℝ) : m₁ v h k= -m₁ v k h := by rw [m₁,m₁];ring
omit J in
lemma flip₂ (v h k : ℝ) : m₂ v h k= -m₂ v k h := by
  rw [m₂,m₂,flip₀ v h,Pattern.angle,Pattern.angle];ring
lemma outer₀ : HasDerivAt (fun u => m₀ b (lengthT z u) β)
    (β*t*Pattern.reach w t^4) t := by
  have hh := ((bottom₀ J.base β β).neg.comp_of_eq t J.change J.arrive.symm)
  simp only [Function.comp_def,Pi.neg_apply,← flip₀,J.corner,neg_neg] at hh
  convert! hh using 1
  have hb := J.pos
  field_simp
lemma outer₁ : HasDerivAt (fun u => m₁ b (lengthT z u) β) (t*Pattern.reach w t^4) t := by
  have hh := ((bottom₁ J.base β β).neg.comp_of_eq t J.change J.arrive.symm)
  simp only [Function.comp_def,Pi.neg_apply,← flip₁,J.corner] at hh
  convert! hh using 1
  have hb := J.pos
  field_simp
lemma outer₂ : HasDerivAt (fun u => m₂ b (lengthT z u) β)
    (Pattern.reach w t^4*(t/β)) t := by
  have hh := ((bottom₂ J.base β β).neg.comp_of_eq t J.change J.arrive.symm)
  simpa only [Function.comp_def,Pi.neg_apply,← flip₂,J.corner,neg_neg] using hh
end Joint

end PL01.Family.TwoQuery.Slate.Boundary
