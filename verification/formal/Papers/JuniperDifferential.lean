import Papers.IrisDirect
import Papers.LarkPair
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

def invRate := (Y.d-2*Y.x)/Y.B^2
def cosRate := (-(2*Y.x*(1/Y.B)+Y.x^2*Y.invRate))/(2*Y.o)
def tauRate := -(1/Y.B+Y.x*Y.invRate)
lemma lin_diff : HasDerivAt Y.lin (2*Y.x-Y.d) Y.x := by
  have hd := hasDerivAt_id' Y.x
  have he := ((((hd.const_mul 2).sub_const Y.cc).mul hd).const_add Y.S)
  convert! he using 1
  rw [cc];ring
end Delta.Data
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma inv_diff : HasDerivAt (fun u => 1/Y.lin u) Y.invRate Y.x := by
  have h := (hasDerivAt_const Y.x (1:ℝ)).div Y.lin_diff (H.lin_pos _).ne'
  convert! h using 1
  rw [Y.lin_eq,Data.invRate];ring
lemma cos2_diff : HasDerivAt (fun u => Y.cos u^2)
    (-(2*Y.x*(1/Y.B)+Y.x^2*Y.invRate)) Y.x := by
  have h := (((hasDerivAt_id' Y.x).pow 2).mul H.inv_diff).const_sub 1
  have he : (fun u => Y.cos u^2)=(fun u => 1-u^2*(1/Y.lin u)) := by
    ext u
    rw [H.cos_sq,Y.sqy_eq]
    have h₁ := H.lin_pos u
    field_simp
  rw [he]
  convert! h using 1
  rw [Y.lin_eq,Pi.pow_apply];ring
lemma cos_diff : HasDerivAt Y.cos Y.cosRate Y.x := by
  have h := H.cos2_diff.sqrt (pow_ne_zero _ (H.cos_pos _).ne')
  simp only [Real.sqrt_sq (H.cos_pos _).le,H.cos_init,Real.sqrt_sq H.o.le] at h
  exact h
lemma tau_diff : HasDerivAt (fun u => Y.cos u*Y.top u) Y.tauRate Y.x := by
  have h := ((hasDerivAt_id' Y.x).mul H.inv_diff).const_sub 1
  have he : (fun u => Y.cos u*Y.top u)=(fun u => 1-u*(1/Y.lin u)) := by
    ext u;rw [Data.top,mul_div_cancel₀ _ (H.cos_pos _).ne'];ring
  rw [he]
  convert! h using 1
  rw [Y.lin_eq,Data.tauRate];ring
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate
