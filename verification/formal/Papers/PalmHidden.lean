import Papers.PalmAll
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

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

structure Silent (z : E) : Prop where
  ax : ⟪f.A,z⟫=0
  bx : ⟪f.B,z⟫=0
  cx : ⟪f.C,z⟫=0
  dx : ⟪f.D,z⟫=0
def hidden (Y : E) :=
  triad q.x q.m f.A f.B f.C ⟪f.A,Y-f.A⟫ ⟪f.B,Y-f.A⟫ ⟪f.C,Y-f.A⟫+
    (⟪f.D,Y-f.A⟫/q.κ) • f.D
def spill (Y : E) := Y-f.A-f.hidden Y
def push (Y : E) := f.speed-(ω/R) • f.spill Y

lemma residual : f.Silent (f.spill Y) := by
  simp only [spill,hidden]
  constructor
  · rw [inner_sub_right,inner_add_right,f.axes.first,real_inner_smul_right,f.ad];ring
  · rw [inner_sub_right,inner_add_right,f.axes.second,real_inner_smul_right,f.bd];ring
  · rw [inner_sub_right,inner_add_right,f.axes.third,real_inner_smul_right,f.cd];ring
  rw [inner_sub_right,inner_add_right,f.Dtri,real_inner_smul_right,f.dd,
    div_mul_cancel₀ _ f.h.kp.ne'];ring

lemma pure (hz : f.Silent z) (i j k : ℝ) :
    ⟪triad q.x q.m f.A f.B f.C i j k,z⟫=0 := by
  simp only [triad,inner_add_left,real_inner_smul_left,hz.ax,hz.bx,hz.cx];ring

lemma pythagoras (Y : E) : ‖f.hidden Y‖^2+‖f.spill Y‖^2=‖Y-f.A‖^2 := by
  have hz : ⟪f.hidden Y,f.spill Y⟫=0 := by
    rw [hidden,inner_add_left,real_inner_smul_left,f.pure f.residual,f.residual.dx];ring
  have hu := norm_add_sq_real (f.hidden Y) (f.spill Y)
  rw [hz,show f.hidden Y+f.spill Y=Y-f.A by unfold spill;abel] at hu
  linarith only [hu]

lemma pushA (Y : E) : ⟪f.A,f.push Y⟫=1 := by
  rw [push,inner_sub_right,real_inner_smul_right,f.residual.ax,Frame.speed,drift,
    f.axes.first];ring
lemma pushT (Y : E) (r : ℝ) : ⟪f.T r,f.push Y⟫=1 := by
  rw [push,inner_sub_right,real_inner_smul_right,f.Tv]
  simp only [Frame.T,Frame.n,Frame.w,inner_add_left,inner_sub_left,real_inner_smul_left,f.residual.ax,
    f.residual.bx,f.residual.cx,f.residual.dx];ring
lemma pushG (Y : E) (z₀ : q.Root s u y) : 1 ≤ ⟪f.grad s u y,f.push Y⟫ := by
  have he : ⟪f.grad s u y,f.spill Y⟫=0 := by
    simp only [Frame.grad,inner_add_left,inner_sub_left,real_inner_smul_left,f.residual.bx,f.residual.cx,f.residual.dx];ring
  rw [push,inner_sub_right,real_inner_smul_right,he,mul_zero,sub_zero]
  exact f.Gv z₀

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
