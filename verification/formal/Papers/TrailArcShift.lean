import Papers.TrailArcClamp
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
namespace Frame
variable (f : Frame Z q)

lemma deflect (Y : E) :
    ⟪f.A-f.B,Y⟫=q.m*(⟪f.n,Y⟫-⟪f.D,Y⟫) := by
  rw [n,inner_add_left,real_inner_smul_left,add_sub_cancel_right]
  have hm:=f.h.m
  field_simp

lemma shift (l i r : ℝ) :
    ⟪f.A-f.B,f.atY l i r-f.center⟫=q.m*f.slope r (f.atY l i r)-
      2*q.m*r*(q.α*i+(1-i)*r*(q.nw+r*q.ww))-q.ρ*(1-i)*r := by
  rw [f.deflect,slope,f.quadratic]
  have he : ⟪f.D,f.atY l i r-f.center⟫=(1-i)*r*q.κ := by
    simp only [center,atY,mix,inner_add_right,inner_sub_right,real_inner_smul_right,f.da,f.db,f.dotD]
    ring
  rw [he,Data.ρ];ring

end Frame

end Arc

end Coin.Trails
end PL01.Family
