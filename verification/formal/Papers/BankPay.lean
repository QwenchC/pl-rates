import Papers.BankReserve
import Papers.BankShare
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

lemma pay (hh : 0≤h) (hu : h≤height B)
    (hm : Mirror.Weave.ratio B≤ m) (ht : m≤1) (C : ClearAt q ℓ y h m x) :
    nRaw q ℓ y m≤dRaw q ℓ y m*reserve B t q y*x := by
  have hd := N.box.dp ((rp B).le.trans hm) ht
  have hx := C.1
  have hdl := N.box.dl
  have hdh := N.box.dh
  have hq := N.box.hq
  have hy := N.box.buf
  rcases le_total 0 (cc q ℓ y) with hc|hc
  · have hz := gp B.run.lt B.run.right
    have hg := gp B.run.lt N.it
    have hp : 0≤(gamma ℓ B.z+gamma ℓ t)/2 := by positivity
    have hb : (gamma ℓ B.z+gamma ℓ t)/2≤1 := by
      linarith only [Cutoff.gamma_le B.run.lt B.run.right,Cutoff.gamma_le B.run.lt N.it]
    have he := N.discount hp hb hh (b:=baseL q ℓ y)
      (mul_le_mul_of_nonneg_left (by unfold baseL;linarith only [N.gZ,N.gT])
        (by unfold wc;positivity))
    have hf := he.trans ((N.price_le hp hb hu).trans (N.from_left hc))
    have e := C.2.1
    rw [unpackL N.box] at e
    apply le_of_mul_le_mul_right _ N.box.dl
    linear_combination e+dRaw q ℓ y m*x*denL q ℓ y*hf
  have hi := B.run.inside_arc (mid_in N.ht)
  have hp := (gp B.run.lt hi).le
  have hb := Cutoff.gamma_le B.run.lt hi
  have he := N.discount hp hb hh
    (mul_le_mul_of_nonpos_left N.gM
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hq.le) hy))
  have hf := he.trans ((N.price_le hp hb hu).trans (N.from_right hc))
  have e := C.2.2
  rw [unpackH N.box] at e
  apply le_of_mul_le_mul_right _ N.box.dh
  linear_combination e+dRaw q ℓ y m*x*denH q ℓ y*hf

lemma space : 0<1-Mirror.Weave.ratio B*y*B.S t := by
  have he := mul_le_of_le_one_left (B.run.nn _ N.ht).1
    ((mul_le_of_le_one_right (rp B).le N.box.hy.2).trans (ru B))
  exact sub_pos.mpr (he.trans_lt N.s_max)

lemma reduce (hh : 0≤h) (hu : h≤height B)
    (hm : Mirror.Weave.ratio B≤ m) (ht : m≤1) (C : ClearAt q ℓ y h m x) :
    18*Mirror.Weave.ratio B*(1-B.S t)*(1+q*y)^2*ww q y ≤
    (1+q)*(1-Mirror.Weave.ratio B*y*B.S t)*reserve B t q y*x := by
  have e := N.pay hh hu hm ht C
  unfold nRaw dRaw at e
  have hw := N.box.wp
  have hs := N.space
  apply le_of_mul_le_mul_right _ (N.box.coeff ((rp B).le.trans hm) ht)
  linear_combination 18*(1+q*y)^2*ww q y*N.fraction hm+(1-Mirror.Weave.ratio B*y*B.S t)*e

end Node

end PL01.Family.PG.Transfer.Seed.Bank
