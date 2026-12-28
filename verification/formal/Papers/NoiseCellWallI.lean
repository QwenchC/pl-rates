import Papers.NoiseArcI
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
namespace Curve
namespace StageWallI
open BoxProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def val (w : ℝ) : ℝ := 135880087928516583348+w*(
      (-2601065999401729483083)+w*(
      12425159031647560405896+w*(
      274886978021003653552+w*(
      (-269685269330822606988)))))
def check (w : Plot) : Plot := 135880087928516583348+w*(
      (-2601065999401729483083)+w*(
      12425159031647560405896+w*(
      274886978021003653552+w*(
      (-269685269330822606988)))))
lemma eval (w : Plot) (p : Point) : (check w).val p=val (w.val p) := by
  norm_num [val,check,Plot.plus,Plot.times,Plot.neg,Plot.numeral]
lemma cont : Continuous val := by unfold val;fun_prop
lemma identity (w : ℝ) : pathI.base (1-aHi) w=val w/240000000000000000000000 := by
  simp only [base,aHi,pathI,val]
  ring

def cell0 := check (0+(Plot.frac 1 16)*Plot.X)
lemma clear0 : cell0.OK radix := by decide +kernel
lemma step0 : Pass val (0) (1/16) := by
  apply piece cont clear0 (y:=1/16) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell0,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell1 := check ((Plot.frac 1 16)+(Plot.frac 1 32)*Plot.X)
lemma clear1 : cell1.OK radix := by decide +kernel
lemma step1 : Pass val (1/16) (3/32) := by
  apply piece cont clear1 (y:=1/32) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell1,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell2 := check ((Plot.frac 3 32)+(Plot.frac 1 128)*Plot.X)
lemma clear2 : cell2.OK radix := by decide +kernel
lemma step2 : Pass val (3/32) (13/128) := by
  apply piece cont clear2 (y:=1/128) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell2,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell3 := check ((Plot.frac 13 128)+(Plot.frac 1 256)*Plot.X)
lemma clear3 : cell3.OK radix := by decide +kernel
lemma step3 : Pass val (13/128) (27/256) := by
  apply piece cont clear3 (y:=1/256) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell3,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell4 := check ((Plot.frac 27 256)+(Plot.frac 1 256)*Plot.X)
lemma clear4 : cell4.OK radix := by decide +kernel
lemma step4 : Pass val (27/256) (7/64) := by
  apply piece cont clear4 (y:=1/256) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell4,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell5 := check ((Plot.frac 7 64)+(Plot.frac 1 64)*Plot.X)
lemma clear5 : cell5.OK radix := by decide +kernel
lemma step5 : Pass val (7/64) (1/8) := by
  apply piece cont clear5 (y:=1/64) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell5,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell6 := check ((Plot.frac 1 8)+(Plot.frac 1 8)*Plot.X)
lemma clear6 : cell6.OK radix := by decide +kernel
lemma step6 : Pass val (1/8) (1/4) := by
  apply piece cont clear6 (y:=1/8) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell6,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

lemma result (w : ℝ) (hw : w∈Icc (0:ℝ) (1/4)) :
    0≤pathI.base (1-aHi) w := by
  have ht : Pass val (0) (1/4) := (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append step0 step1) step2) step3) step4) step5) step6)
  rw [identity]
  exact div_nonneg (ht w hw) (by norm_num)
end StageWallI
end Curve

end PL01.Family.Coin.Noise
