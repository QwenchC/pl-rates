import Papers.PetalFaces
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def scale (a R r : ℝ) := (R^2-r^2)/(2*a)
def merit (a R r d x y F₀ : ℝ) := scale a R r-d*x-(x^2+y^2)-F₀/a
def slack (a R q F₂ : ℝ) := (R^2/2-q-F₂)/a
def offset (a R r d x J₀ : ℝ) := d+x-scale a R r-J₀/a

structure Needs (a R r d x y q F₀ F₂ J₀ J₂ : ℝ) : Prop where
  M : 0≤ merit a R r d x y F₀
  F : 0≤R^2/2-q-F₂
  J : 0≤r^2/2-q-J₂
  dmin : 0≤offset a R r d x J₀

lemma scale_eq (a R r : ℝ) : scale a R r=Planar.cost a R-Planar.cost a r := by
  rw [scale,Planar.cost,Planar.cost,sub_div]

lemma First.margins (A : First x y z R F₀ F₂ T) (ha : 0<a)
    (hq : Planar.cost a w+z^2=q/a) (d r : ℝ)
    (ht : t∈Icc 0 R) (i : Fin 3) :
    ![0,merit a R r d x y F₀,slack a R q F₂] i ≤ Planar.cost a t-
      Planar.cut a R r (1+d) x y z w i (track a R tip₀ T t) := by
  fin_cases i
  · have hl := A.own.bound A.run.cont ha tip₀ ht
    rw [dot₀,dot₀] at hl
    change Planar.cost a R-(-1)-0/a≤_ at hl
    rw [zero_div] at hl
    change 0≤Planar.cost a t-(Planar.cost a R+(track a R tip₀ T t 0+1))
    linarith
  · have hl := A.next.bound A.run.cont ha tip₀ ht
    rw [dot₁,dot₁] at hl
    change Planar.cost a R-(x*(-1)+y*0)-F₀/a≤_ at hl
    change merit a R r d x y F₀≤Planar.cost a t-(Planar.cost a r+
      x*(track a R tip₀ T t 0+(1+d)+x)+y*(track a R tip₀ T t 1+y))
    rw [merit,scale_eq]
    linarith
  · have hl := A.last.bound A.run.cont ha tip₀ ht
    rw [dot₂,dot₂] at hl
    change Planar.cost a R-z*0-F₂/a≤_ at hl
    change slack a R q F₂≤Planar.cost a t-(Planar.cost a w+z*(track a R tip₀ T t 2+z))
    rw [slack,sub_div,sub_div,div_div,← hq]
    unfold Planar.cost at *
    linarith

lemma Second.margins (A : Second x y z r J₀ J₂ T) (ha : 0<a)
    (hq : Planar.cost a w+z^2=q/a) (d R : ℝ)
    (ht : t∈Icc 0 r) (i : Fin 3) :
    ![offset a R r d x J₀,0,slack a r q J₂] i ≤ Planar.cost a t-
      Planar.cut a R r (1+d) x y z w i (track a r (tip₁ d x y) T t) := by
  fin_cases i
  · have hl := A.prev.bound A.run.cont ha (tip₁ d x y) ht
    rw [dot₀,dot₀] at hl
    change Planar.cost a r-(-(1+d)-x)-J₀/a≤_ at hl
    change offset a R r d x J₀≤Planar.cost a t-(Planar.cost a R+(track a r (tip₁ d x y) T t 0+1))
    rw [offset,scale_eq]
    linarith
  · have hl := A.own.bound A.run.cont ha (tip₁ d x y) ht
    rw [dot₁,dot₁] at hl
    change Planar.cost a r-(x*(-(1+d)-x)+y*(-y))-0/a≤_ at hl
    rw [zero_div] at hl
    change 0≤Planar.cost a t-(Planar.cost a r+
      x*(track a r (tip₁ d x y) T t 0+(1+d)+x)+y*(track a r (tip₁ d x y) T t 1+y))
    linarith
  · have hl := A.last.bound A.run.cont ha (tip₁ d x y) ht
    rw [dot₂,dot₂] at hl
    change Planar.cost a r-z*0-J₂/a≤_ at hl
    change slack a r q J₂≤Planar.cost a t-(Planar.cost a w+z*(track a r (tip₁ d x y) T t 2+z))
    rw [slack,sub_div,sub_div,div_div,← hq]
    unfold Planar.cost at *
    linarith

end PL01.Family.TwoQuery.Pattern
