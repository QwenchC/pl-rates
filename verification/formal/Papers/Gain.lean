import Papers.Lens
/-! Paper IV. An algebraic replacement for the concavity argument.
There is no division by the lower curvature, including in the zero-curvature limit. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}


def theta (x r : ℝ) := x^2/(1+r)
lemma theta_id (hr : 0<r) : theta x r*(1+r)=x^2 :=
  div_mul_cancel₀ _ (by positivity)
lemma theta_cancel (hr : 0<r) (he : r^2=1-ℓ*x^2) :
    ℓ*theta x r=1-r := by
  apply mul_right_cancel₀ (show 1+r≠0 by positivity)
  linear_combination ℓ*theta_id (x:=x) hr+he

namespace Lens
variable (M : Lens ℓ K b e A)
include M

lemma at_end (X : Ray ℓ x r) (ha : A*r=1-ℓ*b*x)
    (he : (x-b)^2=e^2*r^2) : theta x r-b*x=ratio b e A*r := by
  by_cases hl : ℓ=0
  · have h1 : A=1 := by nlinarith [M.eqn,M.pos]
    have h2 : r=1 := by nlinarith [X.sq,X.pos]
    rw [h2] at he
    rw [theta,ratio,h1,h2]
    linarith only [he]
  apply mul_left_cancel₀ hl
  linear_combination theta_cancel X.pos X.sq-ha-r*M.cancel

lemma gain_diff (X : Ray ℓ x r) :
    (gain b e A x r-gain b e A 1 K)*(r+K) = A*(1-x^2) := by
  have hk := M.curve
  have he : K^2=1-ℓ*1^2 := by rw [one_pow,mul_one,hk.sq]
  change ((ratio b e A*r-theta x r)-(ratio b e A*K-theta 1 K))*_=_
  linear_combination (ratio b e A)*(X.sq-hk.sq) + (1-x^2)*M.cancel +
    theta_id (x:=1) hk.pos - theta_id (x:=x) X.pos +
    theta 1 K * (theta_cancel X.pos X.sq) - theta x r * (theta_cancel hk.pos he)

lemma gain_le (X : Ray ℓ x r) : gain b e A 1 K ≤ gain b e A x r := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (add_pos X.pos M.curve.pos)
  rw [M.gain_diff X]
  exact mul_nonneg M.pos.le (sub_nonneg.mpr X.sq_lt.le)

lemma end_exact :
    (1+gain b e A 1 K-K*|e|)*(A+K+ℓ*|e|)=K*((1-K*|e|)^2-b^2) := by
  let d := theta 1 K
  let Z := ratio b e A
  have hK : d*(1+K)=1 := by simpa [d] using theta_id (x:=1) M.curve.pos
  have h : ℓ*d=1-K := theta_cancel M.curve.pos (by rw [one_pow,mul_one,M.curve.sq])
  have h' : (d+Z-|e|)*(A+K+ℓ*|e|)=(1-K*|e|)^2-b^2 := by
    have h1 : Z*(A+1)=e^2-b^2 := M.release
    have h2 : ℓ*Z=A-1 := M.cancel
    linear_combination h1+hK+(|e|-d)*h2+(|e|+Z)*h - |e|^2*M.curve.sq - sq_abs e
  have he : 1+gain b e A 1 K-K*|e|=K*(d+Z-|e|) := by
    change 1+(Z*K-d)-_ = _
    linarith only [hK]
  rw [he,mul_assoc,h']

lemma end_strict : K*|e| < 1+gain b e A 1 K := by
  have hh := M.disc
  have hu : |b| < 1-K*|e| := lt_sub_iff_add_lt.mpr hh
  have hv : 0<(1-K*|e|)^2-b^2 := sub_pos.mpr (by
    rw [← sq_abs b];exact pow_lt_pow_left₀ hu (abs_nonneg b) (by decide))
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ M.denominator.le
  rw [M.end_exact]
  exact mul_pos M.curve.pos hv

theorem margin (hp : 0<p) (hp' : p<1) (X : Ray ℓ x r) :
    K*|e| < 1-(1-p)*b*x+p*gain b e A x r := by
  have h0 := M.disc
  have h1 := M.end_strict
  have h2 := M.gain_le X
  have h3 : b*x ≤ |b| := by
    calc
      _ ≤ |b*x| := le_abs_self _
      _ ≤ |b| := by
        rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg b) X.small.le
  linear_combination (1-p)*h0 + p*h1 + p*h2 + (1-p)*h3

end Lens

end PL01.Family.PG.Fan
