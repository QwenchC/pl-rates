import Papers.BankCover
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

structure Box (q ℓ y : ℝ)  : Prop extends Band q ℓ where
  hy : y∈Icc (-1:ℝ) 1

lemma epos (hw : 0 < w) (hn : 0 < x) : 0 < eR w x := by unfold eR;positivity
lemma ppos (hw : 0 < w) (hn : 0 < x) : 0 < pR w x := by unfold pR;positivity
namespace Box
variable (D : Box q ℓ y)
include D
lemma lnn : 0 ≤ ℓ := by linarith only [D.hl]
lemma wzp : 0 < 1-q := sub_pos.mpr D.tq
lemma nzp : 0 < 1-ℓ*q := by nlinarith only [D.tl,D.tq,D.hq]
lemma buf : 0 ≤ 1+y := by linarith only [D.hy.1]
lemma sqy : y^2 ≤ 1 := by nlinarith only [D.hy.1,D.hy.2]
lemma wp' : 1-q ≤ ww q y := by
  unfold ww
  linarith only [mul_le_mul_of_nonneg_left D.sqy D.hq.le]
lemma np' : 1-ℓ*q ≤ nn q ℓ y := by
  unfold nn
  linarith only [mul_le_mul_of_nonneg_left D.sqy (mul_nonneg D.lnn D.hq.le)]
lemma wp : 0 < ww q y := D.wzp.trans_le D.wp'
lemma np : 0 < nn q ℓ y := D.nzp.trans_le D.np'
lemma gp : 0 < gg q y := by
  unfold gg
  have hu : -9 ≤ y*(8-y) := by linarith only [D.sqy,D.hy.1]
  linarith only [mul_le_mul_of_nonneg_left hu D.hq.le,D.tq]
lemma wmp : 0 < 4-q*(y-1)^2 := by
  have h : (y-1)^2 ≤ 4 := by nlinarith only [D.hy.1,D.hy.2]
  linarith only [mul_le_mul_of_nonneg_left h D.hq.le,D.tq]
lemma nmp : 0 < 4-ℓ*q*(y-1)^2 := by
  linarith only [D.wmp,mul_le_mul_of_nonneg_right D.tl.le (mul_nonneg D.hq.le (sq_nonneg (y-1)))]
lemma ptp : 0 < pt q ℓ y := ppos D.wp D.np
lemma pzp : 0 < pz q ℓ := ppos D.wzp D.nzp
lemma fmp : 0 < fm q ℓ y := mul_pos D.nmp (epos D.wmp D.nmp)
lemma dl : 0 < denL q ℓ y := mul_pos (mul_pos (by norm_num) D.ptp) (sq_pos_of_pos D.pzp)
lemma dh : 0 < denH q ℓ y := mul_pos (mul_pos D.ptp D.pzp) D.fmp
lemma st : 0 ≤ sTop q ℓ y := mul_nonneg
  (mul_nonneg (mul_nonneg (sub_nonneg.mpr D.tl.le) D.hq.le) D.buf) D.wzp.le
lemma sb : sTop q ℓ y < sBot q ℓ y := by
  unfold sTop sBot
  have h := mul_le_mul_of_nonneg_left D.hy.2
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr D.tl.le) D.hq.le) D.wzp.le)
  linarith only [h,mul_le_mul_of_nonneg_right D.wp' D.nzp.le,
    mul_le_mul_of_nonneg_left D.np' D.wzp.le,sq_pos_of_pos D.wzp]
lemma coeff (hm : 0 ≤ m) (hu : m ≤ 1) : 0 < sBot q ℓ y-m*y*sTop q ℓ y := by
  have h : m*y ≤ 1 := (mul_le_of_le_one_right hm D.hy.2).trans hu
  exact sub_pos.mpr ((mul_le_of_le_one_left D.st h).trans_lt D.sb)
lemma dp (hm : 0 ≤ m) (hu : m ≤ 1) : 0 < dRaw q ℓ y m :=
  mul_pos (by linarith [D.hq]) (D.coeff hm hu)
lemma nr (hm : 0 < m) : 0 < nRaw q ℓ y m :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hm) (sub_pos.mpr D.sb))
    (sq_pos_of_pos (arg_pos D.hq D.tq D.hy))) D.wp
end Box

end PL01.Family.PG.Transfer.Seed.Bank.Cert
