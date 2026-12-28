import Papers.Disc
/-! Paper IV. Elimination of the two trigonometric coordinates. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}


structure Lens (ℓ K b e A : ℝ) : Prop where
  curve : Curvature ℓ K
  disc : |b|+K*|e|<1
  pos : 0<A
  eqn : A^2=1+ℓ*(e^2-b^2)

theorem parameters (L : Curvature ℓ K) (X : Ray ℓ x r) (Y : Ray ℓ y s) :
    ∃ b e A, Lens ℓ K b e A ∧ x=b+e*r ∧ y=b-e*s ∧ A*r=1-ℓ*b*x ∧ A*s=1-ℓ*b*y := by
  let e := (x-y)/(r+s)
  let b := x-e*r
  let A := r+ℓ*e*x
  have hr := X.pos
  have hs := Y.pos
  have hx : x=b+e*r := by unfold b;ring
  have hy : y=b-e*s := by
    have he : e*(r+s)=x-y := div_mul_cancel₀ _ (by positivity)
    unfold b;linarith only [he]
  have hd := L.diamond X Y hx hy
  have h1 : A*r=1-ℓ*b*x := by
    unfold A b
    linear_combination X.sq
  have h2 : A=s-ℓ*e*y := by
    apply mul_right_cancel₀ (show r+s≠0 by positivity)
    have he : e*(r+s)=x-y := div_mul_cancel₀ _ (by positivity)
    unfold A
    linear_combination X.sq-Y.sq+ℓ*(x+y)*he
  have h3 : A*s=1-ℓ*b*y := by
    rw [h2]
    linear_combination Y.sq - ℓ*y*hy
  have hK := L.pos
  have hl : |ℓ| ≤ 1 := abs_le.mpr ⟨L.low,L.high.le⟩
  have hb : |b|<1 := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hd
  have h4 : |ℓ*b*x| < 1 := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*1*|x| := mul_le_mul_of_nonneg_right
        (mul_le_mul hl hb.le (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using X.small
  have h5 : 0<A := pos_of_mul_pos_left (by rw [h1];exact sub_pos.mpr (abs_lt.mp h4).2) hr.le
  refine ⟨b,e,A,⟨L,hd,h5,?_⟩,hx,hy,h1,h3⟩
  unfold b A
  linear_combination (1+ℓ*e^2)*X.sq

def ratio (b e A : ℝ) := (e^2-b^2)/(A+1)
def gain (b e A w r : ℝ) := ratio b e A*r-w^2/(1+r)

namespace Lens
variable (M : Lens ℓ K b e A)
include M

lemma release : ratio b e A*(A+1)=e^2-b^2 :=
  div_mul_cancel₀ _ (by have := M.pos;positivity)

lemma cancel : ℓ*ratio b e A=A-1 := by
  have hp := M.pos
  apply mul_right_cancel₀ (show A+1≠0 by positivity)
  linear_combination ℓ*M.release-M.eqn

lemma denominator : 0<A+K+ℓ*|e| := by
  have hA := M.pos
  have hK := M.curve.pos
  rcases le_total 0 ℓ with h|h
  · positivity
  have hk : 1 ≤ K := by nlinarith [M.curve.sq]
  have he := M.disc
  nlinarith [abs_nonneg b,abs_nonneg e,mul_le_mul_of_nonneg_right M.curve.low (abs_nonneg e)]

end Lens

end PL01.Family.PG.Fan
