import Papers.AsterBalance
import Papers.AsterIntegrals
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

/-- One weighted arc. D,Z are its two directions in gradient coordinates. -/
structure Lens where
  v : ℝ
  h : ℝ
  k : ℝ
  c : ℝ
  D : Vec
  Z : Vec

namespace Lens
variable (A : Lens)
def lo := reach A.v A.h
def hi := reach A.v A.k
def mass := stream A.v A.c A.D A.Z
def thick := densityV A.v A.c
def mat := form A.v A.h A.k A.c A.D A.Z
def displacement := totalStep A.v A.h A.k A.D A.Z
def along (h : ℝ) : Vec := fun i => A.c*(A.D i/h+A.Z i)
def duration := A.c*angle A.v A.h A.k
def budget (i : Fin 3) := 2*A.c*(A.D i*m₂ A.v A.h A.k+A.Z i*m₁ A.v A.h A.k)

structure Ready : Prop where
  arc : Active A.v A.h A.k
  pos : 0<A.c
  nn : ∀ i,0≤A.D i
  sum : ∑ i,A.D i=1/A.v^2

namespace Ready
variable {A : Lens} (H : A.Ready)
include H
lemma sheet : Sheet A.lo A.hi A.mass A.thick := H.arc.sheet H.pos H.nn _
lemma lo_pos : 0<A.lo := reach_pos H.arc.pos _
lemma hi_pos : 0<A.hi := reach_pos H.arc.pos _
lemma start : A.mass A.lo=A.along A.h := funext (stream_tip H.arc.pos H.arc.first _ _ _)
lemma endval : A.mass A.hi=A.along A.k := funext (stream_tip H.arc.pos H.arc.last _ _ _)
lemma top : A.thick A.lo=A.c/(A.lo*A.h) := density_tip H.arc.pos H.arc.first.le _
lemma bottom : A.thick A.hi=A.c/(A.hi*A.k) := density_tip H.arc.pos H.arc.last.le _
lemma initial (hz : ∑ i,A.Z i=A.h) : loadAt A.mass A.thick A.lo=0 := by
  rw [mass,thick,lo,stream_load H.arc.pos H.arc.first H.sum,hz,sub_self,mul_zero]
lemma telescope : fee A.lo A.hi A.mass A.thick=
    loadAt A.mass A.thick A.hi-loadAt A.mass A.thick A.lo :=
  H.arc.telescope H.sum _ _
lemma prod_eq (i j : Fin 3) : area A.lo A.hi (prod A.mass A.thick i j)=A.mat i j :=
  H.arc.products H.pos _ _ _ _
lemma step_eq (i : Fin 3) : area A.lo A.hi (step A.mass A.thick i)=A.displacement i :=
  H.arc.steps H.pos _ _ _
lemma energy_eq (i : Fin 3) : area A.lo A.hi (energy A.mass i)=A.budget i :=
  stream_work H.arc.toSector _ _ _ _
lemma total : area A.lo A.hi A.thick=A.duration := density_area H.arc.toSector _
lemma divide (i : Fin 3) (hx : x∈Icc A.lo A.hi) :
    step A.mass A.thick i x=A.D i*x+A.Z i*cap A.v x := step_arc H.pos (H.arc.cap hx) _ _ _
end Ready
end Lens

end PL01.Family.TwoQuery.Pattern
