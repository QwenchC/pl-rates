import Papers.BankPay
import Papers.BankChange
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave
open Cert
namespace Node
variable (N : Node B t q y)
include N

lemma reserve_pos (H : B.Room B.tiltMap c t) : 0<reserve B t q y :=
  div_pos (mul_pos (gp B.run.lt B.run.right) (mul_pos (Rp B.run.lt N.it)
    (mul_pos (mul_pos N.box.gp H.hn) H.hu))) B.fp

lemma exact_density (H : B.Room B.tiltMap c t) (k : ℝ) :
    (1-B.S t)*(B.scaleM B.tiltMap k t*B.j B.tiltMap t)*
      ((1+q)*(1-Mirror.Weave.ratio B*y*B.S t)*reserve B t q y)=
    k*speed B t*(18*Mirror.Weave.ratio B*(1-B.S t)*(1+q*y)^2*ww q y) := by
  have hv := B.vp'
  have hz := B.run.hz
  have hn := H.hn
  have hw := H.hw
  have ht := H.hf
  have hu := H.hu
  have hf := B.fp
  have hr := Rp B.run.lt N.it
  have ha := sub_pos.mpr H.angle
  have hg := N.box.gp
  have hy := arg_pos N.box.hq N.box.tq N.box.hy
  have he : 1-Mirror.Weave.ratio B*y*B.S t=(B.v-t*B.S t)/B.v := by
    rw [Mirror.Weave.ratio,lever,← N.ty];field_simp
  have hcap : 1-t*B.tiltMap t=9*w t/gg q y := by
    have et : B.tiltMap t=B.z*(8*(1+y)/gg q y) := by rw [N.hq,N.hy];rfl
    rw [et,← N.we]
    field_simp
    rw [gg,ww,N.hq,← N.ty]
    ring
  have hd : speed B t=(1+q)*(1-q)/(2*B.z*(1+q*y)^2) := by rw [N.hq,N.hy];rfl
  rw [he,hd,← N.gz,j,hcap,reserve,scaleM,flux,coin,rv,rwgt,Mirror.Weave.ratio,lever,N.we]
  generalize B.v-t*B.S t = d at ha ⊢
  field_simp
  ring

lemma density (H : B.Room B.tiltMap c t) (hk : 0<k)
    (hh : 0≤h) (hu : h≤height B) (hm : Mirror.Weave.ratio B≤ m) (ht : m≤1) (C : ClearAt q ℓ y h m x) :
    (1-B.S t)*(B.scaleM B.tiltMap k t*B.j B.tiltMap t) ≤ k*(x*speed B t) := by
  have hp : 0<1+q := by linarith only [N.box.hq]
  have hs := speed_pos N.ht
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hp N.space) (N.reserve_pos H))
  rw [N.exact_density H]
  linear_combination k*speed B t*N.reduce hh hu hm ht C

end Node

end PL01.Family.PG.Transfer.Seed.Bank
