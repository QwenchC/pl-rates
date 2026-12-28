import Papers.TrailArcSigns
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds
variable {q : Data} {s u y i j b x k : ℝ}
variable {Z : Set E}

structure Frame {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Z : Set E) (q : Data) where
  A : E
  B : E
  C : E
  D : E
  h : q.Good
  axes : Axes Z A B C q.x q.m
  ad : ⟪A,D⟫=0
  bd : ⟪B,D⟫=0
  cd : ⟪C,D⟫=0
  dd : ⟪D,D⟫=q.κ
  dz : Perp Z D

namespace Frame
variable (f : Frame Z q)
def n := (1/q.m) • (f.A-f.B)+f.D
def w := ((1/4)/q.x) • f.C-(q.α/q.m) • f.B
def center := q.offset • f.A+f.B
def T (r : ℝ) := f.B+r • f.n+r^2 • f.w
def mix (i r : ℝ) := i • f.A+(1-i) • f.T r
def atY (l i r : ℝ) := l • f.A+f.mix i r
def line (r : ℝ) := (f.T r,q.base+⟪f.T r,f.center⟫)
def grad (s u y : ℝ) := (s^2*u/q.m) • f.B+(1+s^2*y/q.x) • f.C-(W q.a*s) • f.D
def exit (s u y : ℝ) :=
  let G := f.grad s u y
  (G,-q.cost+⟪G,G⟫/2)
def speed := drift q.x q.m f.A f.B f.C
def move (t : ℝ) := bend q.x q.m q.H q.b f.A f.B f.C t

lemma da : ⟪f.D,f.A⟫=0 := (real_inner_comm _ _).trans f.ad
lemma db : ⟪f.D,f.B⟫=0 := (real_inner_comm _ _).trans f.bd
lemma dc : ⟪f.D,f.C⟫=0 := (real_inner_comm _ _).trans f.cd
lemma na : ⟪f.n,f.A⟫=q.x/q.m := by
  rw [n,inner_add_left,real_inner_smul_left,inner_sub_left,f.axes.aa,f.axes.ba,f.da]
  ring
lemma nb : ⟪f.n,f.B⟫= -1 := by
  rw [n,inner_add_left,real_inner_smul_left,inner_sub_left,f.axes.ab,f.axes.bb,f.db]
  have hm:=f.h.m
  field_simp;ring
lemma nc : ⟪f.n,f.C⟫=0 := by
  simp only [n,inner_add_left,inner_sub_left,real_inner_smul_left,f.axes.ac,f.axes.bc,f.dc];ring
lemma nd : ⟪f.n,f.D⟫=q.κ := by
  simp only [n,inner_add_left,inner_sub_left,real_inner_smul_left,f.ad,f.bd,f.dd];ring
lemma wa : ⟪f.w,f.A⟫=0 := by
  simp only [w,inner_sub_left,real_inner_smul_left,f.axes.ca,f.axes.ba];ring
lemma wb : ⟪f.w,f.B⟫= -q.α := by
  simp only [w,inner_sub_left,real_inner_smul_left,f.axes.cb,f.axes.bb]
  have hm:=f.h.m
  field_simp
  ring
lemma wc : ⟪f.w,f.C⟫=1/4 := by
  simp only [w,inner_sub_left,real_inner_smul_left,f.axes.cc,f.axes.bc]
  have hm:=f.h.m
  have hx:=f.h.x
  field_simp
  ring
lemma wd : ⟪f.w,f.D⟫=0 := by
  simp only [w,inner_sub_left,real_inner_smul_left,f.cd,f.bd];ring

end Frame

end Arc

end Coin.Trails
end PL01.Family
