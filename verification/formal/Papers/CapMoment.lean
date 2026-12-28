import Papers.CapSandwich
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

def J0 (θ x : ℝ) := ((θ-2*x)*sin (θ+x)-sin x*sin (θ-2*x))/2
def L0 (θ x : ℝ) := (θ*sin (θ-2*x)/sin θ-(θ-2*x))/2
def K0 (θ x : ℝ) := 17*x*(θ-2*x)^4/192+49*(θ-2*x)^5/1920
def Sl (θ x : ℝ) := sin x*(1-cos (θ-2*x))+cos x*delta (θ-2*x)
def multiplier (θ x : ℝ) := (cos x-sin x/C θ)*cos x*(sin (θ-x)/sin θ)
def rhs (θ x : ℝ) := K0 θ x+multiplier θ x*Sl θ x/2

namespace Zone
variable (A : Zone θ t)
include A

lemma J_eq : J0 θ (θ*t)=θ^2*(1-2*t)*J θ t/2 := by
  have := A.H.pos;have := A.ht;have := A.tsmall;have := A.plus.1
  rw [J0,J,S,S,S,show θ-2*(θ*t)=θ*(1-2*t) by ring,
    show θ+θ*t=θ*(1+t) by ring]
  field_simp
lemma L_eq : L0 θ (θ*t)=θ^3*(1-2*t)*t*D θ t/(2*S θ) := by
  have := A.H.pos;have := A.ht;have := A.tsmall;have := A.H.s
  rw [L0,D,S,S,show θ-2*(θ*t)=θ*(1-2*t) by ring]
  field_simp
omit A in
lemma K_eq (θ t : ℝ) : K0 θ (θ*t)=θ^3*(1-2*t)^2*uPoly (θ^2) t := by
  rw [K0,uPoly,show θ-2*(θ*t)=θ*(1-2*t) by ring]
  ring
lemma Sl_eq : Sl θ (θ*t)=θ^3*(1-2*t)^2*Z θ t := by
  have := A.H.pos;have := A.ht;have := A.tsmall
  rw [Sl,Z,S,V,P,show θ-2*(θ*t)=θ*(1-2*t) by ring, mul_add]
  have hh : 0<1-t*2 := by linarith only [A.tsmall]
  congr 1 <;> field_simp [A.tsmall.ne',hh.ne']
lemma M_eq :
    multiplier θ (θ*t)=gapF θ t*cos (θ*t)*(1-t)*S (θ*(1-t))/(S θ*W θ) := by
  have := A.H.pos;have := A.ht;have := A.tshort;have := A.H.s;have := A.H.cpos
  rw [multiplier,scaledF A.H A.ht,A.H.cW,S,S,show θ-θ*t=θ*(1-t) by ring]
  field_simp
lemma R_eq : rhs θ (θ*t)=θ^3*(1-2*t)^2*R θ t/(2*S θ*W θ) := by
  have := A.H.Wpos;have := S_pos A.H.pos A.H.lt
  rw [rhs,K_eq,A.M_eq,A.Sl_eq,R]
  field_simp

end Zone
end PL01.Family.Relative.Threshold
