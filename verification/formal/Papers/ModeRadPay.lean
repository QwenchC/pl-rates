import Papers.ModeEnds
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable {B : Seed p ℓ β L}

namespace Radial
variable (D : B.Radial)
include D

omit D in
lemma algebra {E F J z L p a r H q : ℝ}
    (hi : (z^2+q)*F^2-2*p*(-z)*(1+q)*a*F+p*H*a^2=E)
    (he : (z^2+q)*(L*F)^2-2*p*z*(1+q)*r*(L*F)+p*H*r^2=E)
    (hj : J=z*(1+q)*(L*F)-H*r-L*((-z)*(1+q)*F-H*a))
    (hs : r+L*a=1) : E+p*J=L^2*E := by
  linear_combination L^2*hi-he+p*hj-p*(2*L*z*F*(1+q)+(L*a-r)*H)*hs

lemma energy : 1+p*B.income L B.z=L^2 := by
  have hi := B.e_form (-B.z) B.run.left
  have he := B.e_form B.z B.run.right
  have hj := B.pay L
  rw [neg_sq] at hi
  rw [D.endF] at he
  rw [D.flux,one_mul,B.mark_eq,B.mark_eq,D.endF,neg_sq] at hj
  apply mul_right_cancel₀ B.run.e_pos.ne'
  rw [add_mul,one_mul,mul_assoc]
  exact algebra hi he hj D.stopX

omit D in
lemma dx : (-B.z)*B.F (-B.z)=B.S (-B.z)-(1-β) := by
  have e := B.first
  unfold Q at e
  linarith only [e]
lemma dy : B.F (-B.z)/B.v=β-ℓ-ℓ*B.S (-B.z) := by
  have e := B.second
  unfold P at e
  rw [D.v] at e ⊢
  rw [div_eq_iff B.run.hz.ne']
  linear_combination e
lemma xend : B.z*B.F B.z=L*(1-β)-(1-B.S B.z) := by
  rw [D.endF]
  linear_combination -L*(dx (B:=B))-D.stopX
lemma yend : B.F B.z/B.v=L*(β-ℓ)-ℓ*(1-B.S B.z) := by
  rw [D.endF,mul_div_assoc,D.dy]
  linear_combination -ℓ*D.stopX
end Radial
end Seed
end PL01.Family.PG.Transfer
