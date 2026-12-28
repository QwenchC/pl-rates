import Papers.NoiseArcI
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
namespace Curve
namespace StagePostI
open BoxProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def val (w : ℝ) : ℝ := (-203460896179896683330400000000000000000000000)+w*(
      1267662654857199980256702604348581549016518564+w*(
      (-2062701325878020635418176610458894527807047919)+w*(
      1052812749811546460444295517435437114733162728+w*(
      (-16416771967504674913736922722456195141326864)+w*(
      (-36810282546142722298719515185187082309213084))))))
def check (w : Plot) : Plot := (-203460896179896683330400000000000000000000000)+w*(
      1267662654857199980256702604348581549016518564+w*(
      (-2062701325878020635418176610458894527807047919)+w*(
      1052812749811546460444295517435437114733162728+w*(
      (-16416771967504674913736922722456195141326864)+w*(
      (-36810282546142722298719515185187082309213084))))))
lemma eval (w : Plot) (p : Point) : (check w).val p=val (w.val p) := by
  norm_num [val,check,Plot.plus,Plot.times,Plot.neg,Plot.numeral]
lemma cont : Continuous val := by unfold val;fun_prop
lemma identity (w : ℝ) : pathI.post w=val w/24000000000000000000000000000000000000000000000 := by
  simp only [post,pre,base,aHi,aLo,pathI,val]
  ring

def cell0 := check ((Plot.frac 1 4)+(Plot.frac 3 8)*Plot.X)
lemma clear0 : cell0.OK radix := by decide +kernel
lemma step0 : Pass val (1/4) (5/8) := by
  apply piece cont clear0 (y:=3/8) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell0,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell1 := check ((Plot.frac 5 8)+(Plot.frac 3 16)*Plot.X)
lemma clear1 : cell1.OK radix := by decide +kernel
lemma step1 : Pass val (5/8) (13/16) := by
  apply piece cont clear1 (y:=3/16) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell1,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell2 := check ((Plot.frac 13 16)+(Plot.frac 3 32)*Plot.X)
lemma clear2 : cell2.OK radix := by decide +kernel
lemma step2 : Pass val (13/16) (29/32) := by
  apply piece cont clear2 (y:=3/32) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell2,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell3 := check ((Plot.frac 29 32)+(Plot.frac 3 64)*Plot.X)
lemma clear3 : cell3.OK radix := by decide +kernel
lemma step3 : Pass val (29/32) (61/64) := by
  apply piece cont clear3 (y:=3/64) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell3,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell4 := check ((Plot.frac 61 64)+(Plot.frac 3 256)*Plot.X)
lemma clear4 : cell4.OK radix := by decide +kernel
lemma step4 : Pass val (61/64) (247/256) := by
  apply piece cont clear4 (y:=3/256) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell4,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell5 := check ((Plot.frac 247 256)+(Plot.frac 3 256)*Plot.X)
lemma clear5 : cell5.OK radix := by decide +kernel
lemma step5 : Pass val (247/256) (125/128) := by
  apply piece cont clear5 (y:=3/256) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell5,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell6 := check ((Plot.frac 125 128)+(Plot.frac 3 128)*Plot.X)
lemma clear6 : cell6.OK radix := by decide +kernel
lemma step6 : Pass val (125/128) (1) := by
  apply piece cont clear6 (y:=3/128) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell6,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

lemma result (w : ℝ) (hw : w∈Icc (1/4:ℝ) (1)) :
    0≤pathI.post w := by
  have ht : Pass val (1/4) (1) := (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append step0 step1) step2) step3) step4) step5) step6)
  rw [identity]
  exact div_nonneg (ht w hw) (by norm_num)
end StagePostI
end Curve

end PL01.Family.Coin.Noise
