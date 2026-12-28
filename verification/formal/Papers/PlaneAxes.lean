import Papers.SignedWalk
/-! Real plane coordinates in arbitrary ambient Hilbert spaces. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K h ε δ r d x y : ℝ} {i j k n : ℕ}

structure Axes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  e : E
  f : E
  l : ‖e‖=1
  r : ‖f‖=1
  ortho : ⟪e,f⟫=0

abbrev H2 := EuclideanSpace ℝ (Fin 2)
def standard : Axes H2 where
  e := EuclideanSpace.single 0 1
  f := EuclideanSpace.single 1 1
  l := by simp
  r := by simp
  ortho := by simp [EuclideanSpace.inner_single_left]

namespace Axes
variable (B : Axes E)

def vec (x y : ℝ) := x • B.e+y • B.f
lemma symm : ⟪B.f,B.e⟫=0 := by rw [real_inner_comm,B.ortho]

lemma dot (x y s t : ℝ) : ⟪B.vec x y,B.vec s t⟫=x*s+y*t := by
  simp only [vec,inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left,
    B.ortho,B.symm,real_inner_self_eq_norm_sq,B.l,B.r]
  ring
lemma square (x y : ℝ) : ‖B.vec x y‖^2=x^2+y^2 := by
  rw [← real_inner_self_eq_norm_sq,B.dot];ring
lemma sub (x y s t : ℝ) : B.vec x y-B.vec s t=B.vec (x-s) (y-t) := by
  unfold vec;module
lemma add (x y s t : ℝ) : B.vec x y+B.vec s t=B.vec (x+s) (y+t) := by
  unfold vec;module
lemma smul (k x y : ℝ) : k • B.vec x y=B.vec (k*x) (k*y) := by unfold vec;module
lemma zero : B.vec 0 0=0 := by simp [vec]
lemma left (x : ℝ) : B.vec x 0=x • B.e := by simp [vec]
lemma right (y : ℝ) : B.vec 0 y=y • B.f := by simp [vec]
lemma first (x y : ℝ) : ⟪B.e,B.vec x y⟫=x := by
  simpa only [B.left,one_smul,one_mul,zero_mul,add_zero] using B.dot 1 0 x y
lemma second (x y : ℝ) : ⟪B.f,B.vec x y⟫=y := by
  simpa only [B.right,one_smul,one_mul,zero_mul,zero_add] using B.dot 0 1 x y
lemma upper (x y : ℝ) : ‖B.vec x y‖ ≤ |x|+|y| := by
  simpa [vec,norm_smul,B.l,B.r] using norm_add_le (x • B.e) (y • B.f)

def send (G : Host E) : Axes G.V where
  e := G.send B.e
  f := G.send B.f
  l := by rw [LinearIsometry.norm_map,B.l]
  r := by rw [LinearIsometry.norm_map,B.r]
  ortho := by rw [LinearIsometry.inner_map_map,B.ortho]

lemma sent (G : Host E) (x y : ℝ) : G.send (B.vec x y)=(B.send G).vec x y := by
  rw [vec,map_add,map_smul,map_smul];rfl

end Axes

end PL01.Family.Interp.PlaneTest
