import Papers.PetalFaces
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def d₀ (k : ℝ) := point 1 k 0
def e₂ := point 0 0 1
def n₀ (k s L : ℝ) := point 0 (k/L) (s/L)
def arr₀ (k W : ℝ) := turn W (d₀ k) e₂
def out₀ (k s L : ℝ) := turn 1 g₀ (n₀ k s L)
def way₀ (k W s L : ℝ) := joinAt (reach W s) (arr₀ k W) (out₀ k s L)
def leg₀ (k W s L V : ℝ) := start V (way₀ k W s L)

def f₀ (x L α : ℝ) := (1-x)*gap 1 L α
def f₂ (z W s L α : ℝ) :=
  z*sag W (1/z) s+(1-z*s)*m₁ 1 L α+z*s*gap 1 L α

structure West (x y z k V W s L α R : ℝ) : Prop extends Hub x y z k V where
  width : 0<W
  w_sq : 1/W^2=1+k^2
  head : 0≤ s
  top : s≤1/z
  span : 0<L
  length : L^2=k^2+s^2
  tail : 0≤α
  order : α≤L
  finish : R=reach 1 α
namespace West
variable (A₀ : West x y z k V W s L α R)
include A₀
lemma left : reach W (1/z)=V := by
  apply reach_eq A₀.width A₀.depth
  rw [A₀.w_sq,A₀.radius,div_pow,one_pow]
lemma mid : reach 1 L=reach W s := by
  apply reach_eq one_pos (reach_pos A₀.width s)
  rw [reach_sq A₀.width,one_div_one_div,A₀.w_sq,A₀.length]
  ring
lemma entry : Sector W (1/z) s := ⟨A₀.width,A₀.head,A₀.top⟩
lemma exit : Sector 1 L α := ⟨one_pos,A₀.tail,A₀.order⟩
lemma early : V≤reach W s := A₀.left ▸ A₀.entry.sorted
lemma late : reach W s≤R := by rw [← A₀.mid,A₀.finish];exact A₀.exit.sorted
lemma end_le : R≤1 := by rw [A₀.finish]; exact reach_le one_pos _
lemma initial : arr₀ k W V=stem k z V := by
  rw [arr₀,← A₀.left,turn_tip A₀.width A₀.entry.hnn,stem]
  congr 1
  ext i
  fin_cases i <;> simp [d₀,e₂,pole,point]
lemma joint : arr₀ k W (reach W s)=out₀ k s L (reach W s) := by
  rw [arr₀,turn_tip A₀.width A₀.head,out₀,← A₀.mid,turn_tip one_pos A₀.span.le]
  congr 1
  have h := A₀.span
  ext i
  fin_cases i <;> simp [d₀,e₂,g₀,n₀,point] <;> field_simp
lemma launch : way₀ k W s L V=stem k z V := by
  rw [way₀,join_left A₀.early,A₀.initial]

lemma approach : Run (arr₀ k W) V (reach W s) := by
  rw [← A₀.left]
  apply turn_run A₀.entry <;> simp only [d₀,e₂,dot_point,A₀.w_sq] <;> ring
lemma depart : Run (out₀ k s L) (reach W s) R := by
  rw [← A₀.mid,A₀.finish]
  apply turn_run A₀.exit
  · rw [g₀,dot_point];norm_num
  · rw [n₀,dot_point]
    have h := A₀.span
    field_simp
    linarith [A₀.length]
  simp [g₀,n₀,dot_point]
lemma run : Run (way₀ k W s L) V R := A₀.approach.join A₀.depart A₀.joint
end West

end PL01.Family.TwoQuery.Pattern
