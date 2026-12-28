import Papers.ModeRoundResult
import Papers.ModeFlatResult
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

def ratioE (p ℓ : ℝ) := (1-p)/(p-ℓ)
def arcE (p ℓ : ℝ) (S F : ℝ → ℝ) (t : ℝ) :=
  (Q S F t)^2+ratioE p ℓ*(P ℓ S F t)^2-(1-p)*n ℓ t*S t^2
def stroke (p ℓ : ℝ) (S F : ℝ → ℝ) (t : ℝ) :=
  -Q S F t+t*ratioE p ℓ*P ℓ S F t

namespace Orbit
variable (U : Orbit p ℓ z S F)
include U

lemma ratio_pos : 0<ratioE p ℓ := div_pos (sub_pos.mpr U.hu) (sub_pos.mpr U.gap)
lemma ratio_eq : ratioE p ℓ*(p-ℓ)=1-p := div_mul_cancel₀ _ (sub_pos.mpr U.gap).ne'
lemma dh (ht : |t|<1) :
    HasDerivAt (fun t => n ℓ t*S t^2)
      (2*S t*((1-ℓ)*t*S t/w t+F t)) t := by
  have e : HasDerivAt (n ℓ) (-2*ℓ*t) t := by
    unfold n
    convert! ((((hasDerivAt_id' t).pow 2).const_mul ℓ).const_sub 1) using 1
    ring
  convert! e.mul ((U.ds t ht).pow 2) using 1
  have := wpos ht
  have := npos U.lt ht
  field_simp
  rw [Pi.pow_apply]
  unfold n w
  ring

lemma e_const (ht : |t|<1) : HasDerivAt (arcE p ℓ S F) 0 t := by
  have h := (((U.dQ ht).pow 2).add (((U.dP ht).pow 2).const_mul (ratioE p ℓ))).sub
    ((U.dh ht).const_mul (1-p))
  convert! h using 1
  · funext y
    simp only [arcE,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,mul_assoc]
  have := wpos ht
  field_simp
  unfold Q P w
  linear_combination -2*S t*(F t-ℓ*t*S t)*U.ratio_eq

lemma stroke_d (ht : |t|<1) :
    HasDerivAt (stroke p ℓ S F) (ratioE p ℓ*P ℓ S F t) t := by
  have e := (U.dQ ht).neg.add
    (((hasDerivAt_id' t).mul_const (ratioE p ℓ)).mul (U.dP ht))
  convert! e using 1
  have := wpos ht
  field_simp
  linear_combination -t*S t*U.ratio_eq

lemma e_same (ht : |t|<1) : arcE p ℓ S F t=arcE p ℓ S F 0 :=
  flat (fun _ ht => U.e_const ht) ht az
lemma e_pos : 0<arcE p ℓ S F 0 := by
  obtain ⟨hs,hf⟩ := U.strict 0 ⟨neg_lt_zero.mpr U.hz,U.hz.le⟩
  have e : arcE p ℓ S F 0 = p*S 0^2+ratioE p ℓ*F 0^2 := by
    unfold arcE Q P n
    ring
  rw [e]
  exact add_pos (mul_pos U.hp (sq_pos_of_pos hs)) (mul_pos U.ratio_pos (sq_pos_of_pos hf))
end Orbit
end PL01.Family.PG.Transfer
