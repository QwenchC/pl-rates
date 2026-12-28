import Papers.IrisFactor
import Papers.IrisSurrogate
import Papers.IrisAlgebra
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}
namespace Delta.Data
variable (Y : Data)

def eta1 := (-(2*(1-Y.x))-Y.ang2 Y.x*(2*Y.x-Y.cc))/Y.sqy Y.x
def eta2 (v : ℝ) :=
  (1-Y.ang2 Y.x-Y.eta1*(2*Y.x-Y.cc+v))/Y.sqy (Y.x+v)

lemma sqy_move (v : ℝ) : Y.sqy (Y.x+v)=Y.sqy Y.x+(2*Y.x-Y.cc)*v+v^2 := by
  rw [sqy,sqy];ring
end Delta.Data

namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma ang2_mul (u : ℝ) : Y.ang2 u*Y.sqy u=(1-u)*(1-u) :=
  div_mul_cancel₀ _ (H.sqy_pos u).ne'
lemma eta_expand (v : ℝ) :
    Y.eta (Y.x+v)=Y.eta Y.x+Y.eta1*v+Y.eta2 v*v^2 := by
  have ht : Y.eta1*Y.sqy Y.x=-(2*(1-Y.x))-Y.ang2 Y.x*(2*Y.x-Y.cc) :=
    div_mul_cancel₀ _ (H.sqy_pos _).ne'
  have hd : Y.eta2 v*Y.sqy (Y.x+v)=1-Y.ang2 Y.x-Y.eta1*(2*Y.x-Y.cc+v) :=
    div_mul_cancel₀ _ (H.sqy_pos _).ne'
  simp only [Data.eta]
  apply mul_right_cancel₀ (H.sqy_pos (Y.x+v)).ne'
  have hs := H.ang2_mul (Y.x+v)
  rw [Y.sqy_move] at hd hs ⊢
  linear_combination hs - H.ang2_mul Y.x - v*ht - v^2*hd

lemma eta_slope : HasDerivAt (fun v => Y.eta (Y.x+v)) Y.eta1 0 := by
  have hr : DifferentiableAt ℝ Y.eta2 0 := by
    have hp : Y.sqy (Y.x+0)≠0 := (H.sqy_pos _).ne'
    unfold Data.eta2
    unfold Data.sqy at hp ⊢
    fun_prop (disch:=assumption)
  have hs := ((hasDerivAt_id' (0:ℝ)).const_mul Y.eta1).const_add (Y.eta Y.x)
  have hd := hr.hasDerivAt.mul ((hasDerivAt_id' (0:ℝ)).pow 2)
  have he : (fun v => Y.eta (Y.x+v))=
      (fun v => Y.eta Y.x+Y.eta1*v+Y.eta2 v*v^2) := funext H.eta_expand
  rw [he]
  simpa using! hs.add hd
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate
