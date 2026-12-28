import Family.RReply
/-! Three scalar axes for the adaptive reply. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle

/-- A scalar second answer. In the basis A,B,C, the lifted second query
has coordinates (i,j,0). The projections of the two velocities differ
only on the first and last axes. -/
structure Sheet (a δ h : ℝ) where
  D : ℝ
  i : ℝ
  j : ℝ
  c : ℝ
  b : ℝ
  r : ℝ
  dim : 0 < D
  height : r ∈ Icc 0 (mid a δ)
  rate : 1-7*δ/4 ≤ c
  speed : (1+c^2)/width a δ + b^2/D ≤ 1/2
  forward : 1 ≤ i-h+j*b
  backward : 1 ≤ (i-h)*c+j*b
  active : (i-h)*(i-1)*width a δ+j^2*D ≤ r
  base : (1 ≤ c ∧ r ≤ (i-1)*width a δ) ∨ r+49/16 ≤ (i-1)*width a δ
  tail : mid a δ+width a δ ≤ r+(i-h)*(10-i)*width a δ+j*(10-j)*D

structure Frame (a δ D h : ℝ) (A B C X Y : E) : Prop where
  AA : ⟪A,A⟫=width a δ
  BB : ⟪B,B⟫=D
  CC : ⟪C,C⟫=width a δ
  AB : ⟪A,B⟫=0
  AC : ⟪A,C⟫=0
  BC : ⟪B,C⟫=0
  XA : ⟪X,A⟫=0
  XB : ⟪X,B⟫=0
  XC : ⟪X,C⟫=0
  YA : ⟪Y,A⟫=h*width a δ
  YB : ⟪Y,B⟫=0
  YC : ⟪Y,C⟫=0

variable {a δ D h : ℝ} {A B C X Y : E}

def tri (A B C : E) (i j k : ℝ) : E := i • A+j • B+k • C

section
omit [CompleteSpace E]
namespace Frame

variable (f : Frame a δ D h A B C X Y)

include f

lemma BA : ⟪B,A⟫=0 := by rw [real_inner_comm,f.AB]
lemma CA : ⟪C,A⟫=0 := by rw [real_inner_comm,f.AC]
lemma CB : ⟪C,B⟫=0 := by rw [real_inner_comm,f.BC]

lemma dotA (i j k : ℝ) : ⟪A,tri A B C i j k⟫=i*width a δ := by
  simp only [tri,mul_zero,add_zero,inner_add_right,real_inner_smul_right,f.AA,f.AB,f.AC]

lemma dotB (i j k : ℝ) : ⟪B,tri A B C i j k⟫=j*D := by
  simp only [tri,mul_zero,add_zero,zero_add,inner_add_right,real_inner_smul_right,f.BB,f.BA,f.BC]

lemma dotC (i j k : ℝ) : ⟪C,tri A B C i j k⟫=k*width a δ := by
  simp only [tri,mul_zero,add_zero,zero_add,inner_add_right,real_inner_smul_right,f.CC,f.CA,f.CB]

lemma dotX (i j k : ℝ) : ⟪X,tri A B C i j k⟫=0 := by
  simp only [tri,mul_zero,add_zero,inner_add_right,real_inner_smul_right,f.XA,f.XB,f.XC]

lemma dotY (i j k : ℝ) : ⟪Y,tri A B C i j k⟫=i*(h*width a δ) := by
  simp only [tri,mul_zero,add_zero,inner_add_right,real_inner_smul_right,f.YA,f.YB,f.YC]

lemma dot (i j k x y z : ℝ) :
    ⟪tri A B C i j k,tri A B C x y z⟫=i*x*width a δ+j*y*D+k*z*width a δ := by
  unfold tri
  simp only [inner_add_left,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    f.AA,f.AB,f.AC,f.BA,f.BB,f.BC,f.CA,f.CB,f.CC]
  ring

end Frame

namespace Sheet

variable (q : Sheet a δ h)
def M (A B C : E) := tri A B C q.i q.j 0
def Z (A B C : E) := tri A B C 10 10 1
def vel (A B C : E) (x z : ℝ) := tri A B C (x/width a δ) (q.b/q.D) (z/width a δ)

lemma vel_norm (t : Small a δ) (f : Frame a δ q.D h A B C X Y) {x z : ℝ}
    (he : x^2+z^2=1+q.c^2) :
    ⟪q.vel A B C x z,q.vel A B C x z⟫ ≤ 1/2 := by
  have hw : 0 < width a δ := by linarith only [t.sizes.1]
  have hd := q.dim
  rw [vel,f.dot]
  refine le_trans (le_of_eq ?_) q.speed
  field_simp
  linarith only [congrArg (fun r => q.D*r) he]

lemma vel_dot (t : Small a δ) (f : Frame a δ q.D h A B C X Y) (x z : ℝ) :
    ⟪q.M A B C-Y,q.vel A B C x z⟫=(q.i-h)*x+q.j*q.b := by
  have hw : 0 < width a δ := by linarith only [t.sizes.1]
  have hd := q.dim
  rw [vel,M,inner_sub_left,f.dot,f.dotY]
  field_simp
  ring


theorem reply (t : Small a δ) (f : Frame a δ q.D h A B C X Y) :
    Reply a δ A X Y (q.M A B C) (Z A B C) C (q.vel A B C 1 q.c) (q.vel A B C q.c 1)
      (first a δ+q.r) := by
  have hw : 0 < width a δ := by linarith only [t.sizes.1]
  have fa (x y : ℝ) : ⟪A,q.vel A B C x y⟫=x := by
    rw [vel,f.dotA,div_mul_cancel₀ _ hw.ne']
  have fc (x y : ℝ) : ⟪C,q.vel A B C x y⟫=y := by
    rw [vel,f.dotC,div_mul_cancel₀ _ hw.ne']
  refine ⟨f.AA,f.CC,q.vel_norm t f (by ring),q.vel_norm t f (by ring),
     f.dotX _ _ _,f.dotX _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [M,inner_sub_right,f.dotX,f.XA,sub_zero]
  · rw [Z,inner_sub_right,f.dotX,f.XA,sub_zero]
  · rw [fa]
  · rw [fa];exact q.rate
  · rw [q.vel_dot t f, mul_one];exact q.forward
  · rw [q.vel_dot t f];exact q.backward
  · rw [fc];exact q.rate
  · rw [fc]
  · linarith only [q.height.1]
  · unfold last;linarith only [q.height.2]
  · rw [M,inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_comm A,f.dotA,f.dot,f.YA,f.dotY]
    linarith only [q.active]
  · rw [fa,M,inner_sub_right,f.dotA,f.AA]
    rcases q.base with ⟨ha,hb⟩ | he
    · exact Or.inl ⟨ha,by linarith only [hb]⟩
    · exact Or.inr (by linarith only [he])
  · rw [M,Z,inner_sub_right,f.dotC,f.dotC];ring
  · rw [Z,inner_sub_right,f.CA,f.dotC];ring
  · rw [Z,inner_sub_right,f.dotA,f.AA,full,last]
    linarith only [hw,t.sizes.1,t.sizes.2.2.2]
  · rw [M,Z,inner_sub_left,inner_sub_right,inner_sub_right,f.dot,f.dot,f.dotY,f.dotY,full,last]
    linarith only [q.tail]
  · rw [Z,inner_sub_right,f.dotC,f.CC];ring
end Sheet
end
