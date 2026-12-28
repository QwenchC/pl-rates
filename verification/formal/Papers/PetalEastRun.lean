import Papers.PetalEast
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}
namespace East
variable (A₁ : East x y z k V b o w τ t l β r)
include A₁

lemma main_dir : ⟪e₁ x y b,e₁ x y b⟫=1/b^2 := by
  have hb := A₁.side
  rw [e₁,dot_point]
  field_simp
  linarith [A₁.bs]
lemma perp_dir : ⟪n₁ x o b,n₁ x o b⟫=1 := by
  have hb := A₁.side
  rw [n₁,dot_point,A₁.orient]
  field_simp
  linarith [A₁.bs]
lemma pair_dir : ⟪d₁ x y b z,d₁ x y b z⟫=1/w^2 := by
  have hd := A₁.main_dir
  rw [e₁,dot_point] at hd
  rw [d₁,dot_point,A₁.w_sq]
  linear_combination hd
lemma approach : Run (arr₁ x y b z o w) V (reach w t) := by
  rw [← A₁.left]
  apply turn_run A₁.entry A₁.pair_dir A₁.perp_dir
  rw [d₁,n₁,dot_point,A₁.orient]
  ring
lemma post_dir : ⟪z₁ x o b z t l,z₁ x o b z t l⟫=1 := by
  have hl := A₁.span
  have hp := A₁.perp_dir
  rw [n₁,dot_point] at hp
  rw [z₁,dot_point]
  apply mul_right_cancel₀ (pow_ne_zero 2 hl.ne')
  simp only [← sq,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hl.ne')]
  linear_combination (norm:=ring) t^2*hp - A₁.length
lemma depart : Run (out₁ x y b z o t l) (reach w t) r := by
  rw [← A₁.mid,A₁.finish]
  apply turn_run A₁.exit A₁.main_dir A₁.post_dir
  rw [e₁,z₁,dot_point,A₁.orient]
  ring
lemma run : Run (way₁ x y b z o w t l) V r := A₁.approach.join A₁.depart A₁.joint
lemma main_proj : ⟪g₁ x y,e₁ x y b⟫=1 := by
  rw [dot₁]
  change x*(x/b^2)+y*(y/b^2)=1
  have hb := A₁.side
  field_simp
  linarith [A₁.bs]
lemma early_proj (u : ℝ) : ⟪g₁ x y,arr₁ x y b z o w u⟫=u := by
  apply turn_active
  · rw [dot₁]
    exact (dot₁ x y (e₁ x y b)).symm.trans A₁.main_proj
  rw [dot₁,n₁,A₁.orient]
  change x*(y/b)+y*(-x/b)=0
  ring
lemma late_proj (u : ℝ) : ⟪g₁ x y,out₁ x y b z o t l u⟫=u := by
  apply turn_active A₁.main_proj
  rw [dot₁,A₁.orient]
  change x*(t*(y/b)/l)+y*(t*(-x/b)/l)=0
  ring
lemma own_y (u : ℝ) : ⟪g₁ x y,way₁ x y b z o w t l u⟫=u := by
  by_cases h : u≤reach w t
  · rw [way₁,join_left h,A₁.early_proj]
  rw [way₁,join_right A₁.joint (le_of_not_ge h),A₁.late_proj]
end East

end PL01.Family.TwoQuery.Pattern
