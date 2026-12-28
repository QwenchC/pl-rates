import Papers.RadialAlgebra
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def den (t : ℝ) := 1+t^2+(1+ℓ)*L.rad t
def d (t : ℝ) := (1-ℓ)/L.den t
def α (t : ℝ) := L.d t*L.rad t
def rβ (t : ℝ) := 1-L.d t*(L.rad t+t^2)
def rL (t : ℝ) := L.diag t+L.J t*L.rad t
def yR (p ℓ t : ℝ) := t^2*(1-p)/(p-ℓ)
def rE (t : ℝ) := (L.d t)^2*Radial.cost p ℓ (t^2) (L.rad t)/(2*p*(p-ℓ))
def norm (t : ℝ) := Radial.slope ℓ (L.diag t) (L.J t) (L.rad t)
def partialZ (t : ℝ) := Radial.partialZ p ℓ (t^2) (L.diag t) (L.G t) (L.J t) (L.rad t)
def speed (t : ℝ) := Radial.pos p ℓ (t^2) (L.diag t) (L.G t) (L.J t) (L.rad t)
def direction (t : ℝ) := Radial.dir p ℓ (t^2) (L.diag t) (L.G t) (L.J t)

variable {L}
namespace Spot
variable (D : L.Spot z)
include D

lemma den_pos : 0<L.den z := add_pos_of_pos_of_nonneg
  (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
  (mul_nonneg (by linarith [L.hl]) D.rad_nn)
lemma dp : 0<L.d z := div_pos (sub_pos.mpr L.lt) D.den_pos
lemma norm_pos : 0<L.norm z := D.normal
lemma req : Radial.eq ℓ (z^2) (L.diag z) (L.G z) (L.J z) (L.rad z)=0 := by
  have h := D.radial
  rw [lin,delta] at h
  unfold Radial.eq
  linarith only [h]

lemma rb : L.rβ z-ℓ=L.d z*(1+ℓ*L.rad z) := by
  have h : L.d z*L.den z=1-ℓ := div_mul_cancel₀ _ D.den_pos.ne'
  unfold den at h
  unfold rβ
  linarith only [h]

lemma d_eq : L.d z=L.rβ z-ℓ-ℓ*L.α z := by rw [D.rb,α];ring

lemma right_energy : 2*p*L.rE z=(1-L.rβ z)^2+(L.rβ z-ℓ)^2*yR p ℓ z-
    (1-p)*n ℓ z*L.α z^2 := by
  have hp := L.hp
  have hg := sub_pos.mpr L.gap
  rw [D.rb,α,rβ,rE,Radial.cost,yR,n]
  field_simp
  ring

lemma speed_pos (hz : 0<z) : 0<L.speed z := by
  have h1 := L.strict_top hz D.hu
  have h2 := L.strict_bot hz D.hu
  have h3 := L.strict_mixed hz D.hu
  rw [L.top_eq,w] at h1
  rw [L.bot_eq,n] at h2
  rw [L.top_eq,L.bot_eq,n,w] at h3
  have hU : 0<Radial.U ℓ (z^2) (L.diag z) (L.G z) := by
    apply pos_of_mul_pos_right _ hz.le
    unfold Radial.U
    linarith only [h1]
  have hV : 0<Radial.V0 p ℓ (z^2) (L.diag z) (L.J z) := by
    apply pos_of_mul_pos_right _ hz.le
    unfold Radial.V0
    linarith only [h2]
  have hT : 0<Radial.T p ℓ (z^2) (L.G z) (L.J z) := by
    apply pos_of_mul_pos_right _ hz.le
    unfold Radial.T
    linarith only [h3]
  have hh := D.rad_nn
  unfold speed Radial.pos
  positivity

lemma rad_cont : ContinuousAt L.rad z := by
  exact D.radial_root.continuous (continuousAt_const.mul (L.cJ D.mem))
    (by have := L.cA D.abs;unfold lin;fun_prop) (L.cdelta D.mem)

lemma den_cont : ContinuousAt L.den z := by have := D.rad_cont;unfold den;fun_prop
lemma d_cont : ContinuousAt L.d z := continuousAt_const.div D.den_cont D.den_pos.ne'
lemma br_cont : ContinuousAt L.rβ z := by have := D.d_cont;have := D.rad_cont;unfold rβ;fun_prop
lemma lr_cont : ContinuousAt L.rL z :=
  (L.cA D.abs).add ((L.cJ D.mem).mul D.rad_cont)
end Spot
end Frame
end PL01.Family.PG.Transfer
