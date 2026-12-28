import Papers.Block
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}

namespace Block
variable (K : Block E m n)

@[simp] lemma projJA (y : Space m) : project K.J (K.A y)=0 := by
  apply ext_inner_left ℝ
  intro x
  rw [← dual,K.ja,inner_zero_right]

@[simp] lemma projAJ (x : Plane) : project K.A (K.J x)=0 := by
  apply ext_inner_left ℝ
  intro y
  rw [← dual,real_inner_comm,K.ja,inner_zero_right]

@[simp] lemma projBJ (x : Plane) : project K.B (K.J x)=0 := by
  apply ext_inner_left ℝ
  intro y
  rw [← dual,real_inner_comm,K.jb,inner_zero_right]

@[simp] lemma projBA (x : Space m) : project K.B (K.A x)=0 := by
  apply ext_inner_left ℝ
  intro y
  rw [← dual,real_inner_comm,K.ab,inner_zero_right]

def R (x : E) := x-K.J (project K.J x)-K.A (project K.A x)

@[simp] lemma projJR (x : E) : project K.J (K.R x)=0 := by simp [R]
@[simp] lemma projAR (x : E) : project K.A (K.R x)=0 := by simp [R]
@[simp] lemma projBR (x : E) : project K.B (K.R x)=project K.B x := by simp [R]
@[simp] lemma RJ (x : Plane) : K.R (K.J x)=0 := by simp [R]
@[simp] lemma R0 : K.R 0=0 := by simp [R]

lemma Rsub (x y : E) : K.R (x-y)=K.R x-K.R y := by
  simp only [R,map_sub]
  abel

lemma sum_sq (x : E) (j : Plane) (a : Space m) :
    ‖K.J j+K.A a+K.R x‖^2=‖j‖^2+‖a‖^2+‖K.R x‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,K.ja,K.J.norm_map,K.A.norm_map]
  simp [dual]

lemma total (x : E) : ‖x‖^2=‖project K.J x‖^2+‖project K.A x‖^2+‖K.R x‖^2 := by
  rw [← K.sum_sq]
  congr 2
  unfold R
  abel

lemma Rdual (x y : E) : ⟪K.R x,y⟫=⟪K.R x,K.R y⟫ := by
  have h : K.R y = y-K.J (project K.J y)-K.A (project K.A y) := rfl
  rw [h,inner_sub_right,inner_sub_right,
    real_inner_comm (K.J _) (K.R x),real_inner_comm (K.A _) (K.R x),dual,dual]
  simp

lemma projAB (x : E) : ‖project K.A x‖^2+‖project K.B x‖^2 ≤ ‖x‖^2 := by
  have h := decompose K.B (K.R x)
  rw [K.projBR] at h
  linarith only [h,K.total x,sq_nonneg ‖project K.J x‖,sq_nonneg ‖rest K.B (K.R x)‖]

end Block

end PL01.Family.Relative.OneQuery.Haar
