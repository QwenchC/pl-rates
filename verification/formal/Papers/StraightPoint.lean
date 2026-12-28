import Papers.RadialLaw
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def usign (t : ℝ) := Radial.U ℓ (t^2) (L.diag t) (L.G t)
def sβ (t : ℝ) := ℓ+(1-ℓ)/(1+L.o t)
def sL (t : ℝ) := L.diag t+p*((1+L.o t)/(1-ℓ)-t^2*L.G t)
def yS (t : ℝ) := L.o t^2*(1-p)/(t^2*(p-ℓ))
def sE (t : ℝ) := ((1-L.sβ t)^2+(L.sβ t-ℓ)^2*L.yS t)/(2*p)
def oRate (t : ℝ) := (1-ℓ)*w t*L.usign t*L.o t^2/(1+L.o t^2)
def sRate (t : ℝ) := va p ℓ (t^2) (L.G t) (L.J t)-
  p*(vz ℓ (t^2)*L.G t+t^2*vg ℓ (t^2) (L.diag t) (L.G t))

variable {L}
namespace Spot
variable (D : L.Spot z)
include D
lemma up (hz : 0<z) : 0<L.usign z := by
  have h := L.strict_top hz D.hu
  rw [L.top_eq,w] at h
  apply pos_of_mul_pos_right _ hz.le
  unfold usign Radial.U
  linarith only [h]

lemma fast (hz : 0<z) : 0<L.oRate z := by
  have h1 := D.up hz
  have h2 := wpos D.abs
  have h3 := o_pos L z
  have h4 := sub_pos.mpr L.lt
  unfold oRate
  positivity

omit D in
lemma op (L : Frame p ℓ) (z : ℝ) : 0<1+L.o z := by have := o_pos L z; positivity

omit D in
lemma beta_eq (L : Frame p ℓ) (z : ℝ) : L.sβ z=(1+ℓ*L.o z)/(1+L.o z) := by
  have h := (op L z)
  unfold sβ
  field_simp
  ring
omit D in
lemma first (L : Frame p ℓ) (z : ℝ) : 1-L.sβ z=(1-ℓ)/(1+L.o z)*L.o z := by
  have h := (op L z)
  unfold sβ
  field_simp
  ring

omit D in
lemma s_hi (L : Frame p ℓ) (z : ℝ) : L.sβ z<1 := by
  apply sub_pos.mp
  rw [first]
  exact mul_pos (div_pos (sub_pos.mpr L.lt) (op L z)) (o_pos L z)

lemma line_cont : ContinuousAt L.line z := by
  have := L.cG D.mem
  unfold line w
  fun_prop

lemma o_cont : ContinuousAt L.o z :=
  (straight_root L z).continuous continuousAt_const D.line_cont continuousAt_const
lemma bs_cont : ContinuousAt L.sβ z :=
  continuousAt_const.add (continuousAt_const.div (continuousAt_const.add D.o_cont) (op L z).ne')
lemma ls_cont : ContinuousAt L.sL z := by
  have := L.cA D.abs
  have := L.cG D.mem
  have := D.o_cont
  have := sub_pos.mpr L.lt
  unfold sL
  fun_prop (disch:=positivity)

lemma upper_step : (1+ℓ)/2<L.sβ z := by
  have ho := D.o_lt
  rw [beta_eq,lt_div_iff₀ (op L z)]
  linarith only [mul_pos (sub_pos.mpr L.lt) (sub_pos.mpr ho)]
end Spot
end Frame
end PL01.Family.PG.Transfer
