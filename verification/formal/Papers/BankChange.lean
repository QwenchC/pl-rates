import Papers.BankNode
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

open Cert

def shift (B : Seed p ℓ β L) (t : ℝ) := Cert.arg (B.z^2) (t/B.z)
def speed (B : Seed p ℓ β L) (t : ℝ) :=
  (1+B.z^2)*(1-B.z^2)/(2*B.z*(1+B.z^2*(t/B.z))^2)

lemma shift_start (B : Seed p ℓ β L) : shift B (-B.z)=0 := by
  simp [shift,Cert.arg,neg_div,div_self B.run.hz.ne']

lemma shift_end (B : Seed p ℓ β L) : shift B B.z=1 := by
  rw [shift,Cert.arg,div_self B.run.hz.ne',mul_one]
  field_simp
  ring

lemma speed_buf (ht : t∈B.arcSet) : 0<1+B.z^2*(t/B.z) :=
  arg_pos (sq_pos_of_pos B.run.hz) (zp B) (Mirror.Weave.yp ht)
lemma speed_pos (ht : t∈B.arcSet) : 0< speed B t := by
  have hz := B.run.hz
  have hh := sub_pos.mpr (zp B)
  have hy := speed_buf ht
  unfold speed
  positivity

lemma shift_d (ht : t∈B.arcSet) : HasDerivAt (shift B) (speed B t) t := by
  have hz := B.run.hz
  have hy := speed_buf ht
  have hi := (hasDerivAt_id' t).div_const B.z
  have hd := ((hi.const_add 1).const_mul (1+B.z^2)).div
    (((hi.const_mul (B.z^2)).const_add 1).const_mul 2)
    (show 2*(1+B.z^2*(t/B.z))≠0 by positivity)
  convert! hd using 1
  unfold speed
  field_simp
  ring

lemma speed_cont (ht : t∈B.arcSet) : ContinuousAt (speed B) t := by
  have hz := B.run.hz
  have hy := speed_buf ht
  unfold speed
  fun_prop (disch:=positivity)

end PL01.Family.PG.Transfer.Seed.Bank
