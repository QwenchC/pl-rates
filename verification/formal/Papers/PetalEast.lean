import Papers.PetalFaces
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def e₁ (x y b : ℝ) := point (x/b^2) (y/b^2) 0
def d₁ (x y b z : ℝ) := point (x/b^2) (y/b^2) (1/z)
def n₁ (x o b : ℝ) := point o (-x/b) 0
def z₁ (x o b z t l : ℝ) := point (t*o/l) (t*(-x/b)/l) ((1/z)/l)
def arr₁ (x y b z o w : ℝ) := turn w (d₁ x y b z) (n₁ x o b)
def out₁ (x y b z o t l : ℝ) := turn b (e₁ x y b) (z₁ x o b z t l)
def way₁ (x y b z o w t l : ℝ) :=
  joinAt (reach w t) (arr₁ x y b z o w) (out₁ x y b z o t l)
def leg₁ (x y b z o w t l V : ℝ) := start V (way₁ x y b z o w t l)
def j₀ (o w τ t b l β : ℝ) := o*(sag w τ t+(τ-t)*m₁ b l β+t*gap b l β)
def j₂ (b l β : ℝ) := gap b l β

structure East (x y z k V b o w τ t l β r : ℝ) : Prop extends Hub x y z k V where
  side : 0<b
  bs : b^2=x^2+y^2
  orient : o=y/b
  angle : x/b^2+τ*o=1
  width : 0<w
  w_sq : 1/w^2=1/b^2+1/z^2
  head : 0≤ t
  top : t≤τ
  span : 0<l
  length : l^2=t^2+1/z^2
  tail : 0≤β
  order : β≤l
  finish : r=reach b β
namespace East
variable (A₁ : East x y z k V b o w τ t l β r)
include A₁
lemma front : 0<o := by rw [A₁.orient];exact div_pos A₁.pos A₁.side
lemma frame : 1/b^2+τ^2=1+k^2 := by
  have hb := A₁.side
  have hy := A₁.pos
  have ho := A₁.front
  have hk : k=(1-x)/y := by rw [eq_div_iff hy.ne'];linarith [A₁.cent]
  have ht : τ=(1-x/b^2)/o := by rw [eq_div_iff ho.ne'];linarith [A₁.angle]
  rw [hk,ht,A₁.orient]
  field_simp
  linear_combination (norm:=ring) (b^2-1)*A₁.bs
lemma left : reach w τ=V := by
  apply reach_eq A₁.width A₁.depth
  rw [A₁.w_sq,A₁.radius,← A₁.frame]
  ring
lemma mid : reach b l=reach w t := by
  apply reach_eq A₁.side (reach_pos A₁.width t)
  rw [reach_sq A₁.width,one_div_one_div,A₁.w_sq,A₁.length]
  ring
lemma entry : Sector w τ t := ⟨A₁.width,A₁.head,A₁.top⟩
lemma exit : Sector b l β := ⟨A₁.side,A₁.tail,A₁.order⟩
lemma early : V≤reach w t := A₁.left ▸ A₁.entry.sorted
lemma late : reach w t≤r := by rw [← A₁.mid,A₁.finish];exact A₁.exit.sorted
lemma end_le : r≤b := by rw [A₁.finish]; exact reach_le A₁.side _
lemma pole_eq : d₁ x y b z+τ • n₁ x o b=pole k z := by
  have hb := A₁.side
  have hy := A₁.pos
  ext i
  fin_cases i
  · exact A₁.angle
  · change y/b^2+τ*(-x/b)=k
    have he := A₁.angle
    rw [A₁.orient] at he
    field_simp at he ⊢
    apply mul_right_cancel₀ hy.ne'
    linear_combination (norm:=ring) -x*he - A₁.bs - b^2*A₁.cent
  simp [d₁,n₁,pole,point]
lemma initial : arr₁ x y b z o w V=stem k z V := by
  rw [arr₁,← A₁.left,turn_tip A₁.width A₁.entry.hnn,stem,A₁.pole_eq]
lemma joint : arr₁ x y b z o w (reach w t)=out₁ x y b z o t l (reach w t) := by
  rw [arr₁,turn_tip A₁.width A₁.head,out₁,← A₁.mid,turn_tip A₁.side A₁.span.le]
  congr 1
  have h := A₁.span
  ext i
  fin_cases i <;> simp [d₁,e₁,n₁,z₁,point] <;> field_simp
lemma launch : way₁ x y b z o w t l V=stem k z V := by
  rw [way₁,join_left A₁.early,A₁.initial]
end East

end PL01.Family.TwoQuery.Pattern
