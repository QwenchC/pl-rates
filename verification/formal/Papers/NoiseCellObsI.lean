import Papers.NoiseArcI
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
namespace Curve
namespace StageObsI
open BoxProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def val (w : ℝ) : ℝ := 3389910975808681252633635429659818109975996362229661061076766030815253399+w*(
      (-7360181262112979389883866722698251920371034412385416096795842264524896296)+w*(
      4276823508674161054644805076171473592240877701999936068578181940278865892+w*(
      (-288982033999552492510927232915644341676741049139800143284284828883940440)+w*(
      (-12799612184437757866297101330049460748195177724939453359769703651321046)+w*(
      1046228401336933514511809577835841505136876770670848868845840023858280+w*(
      17757455652168637325885990687845088984621770510871820386712098064548+w*(
      87685371404151029996625570451494821257069414958846303994502755156888+w*(
      (-5682042538596623497205334405232328469072392406950601027253232444361)))))))))
def check (w : Plot) : Plot := 3389910975808681252633635429659818109975996362229661061076766030815253399+w*(
      (-7360181262112979389883866722698251920371034412385416096795842264524896296)+w*(
      4276823508674161054644805076171473592240877701999936068578181940278865892+w*(
      (-288982033999552492510927232915644341676741049139800143284284828883940440)+w*(
      (-12799612184437757866297101330049460748195177724939453359769703651321046)+w*(
      1046228401336933514511809577835841505136876770670848868845840023858280+w*(
      17757455652168637325885990687845088984621770510871820386712098064548+w*(
      87685371404151029996625570451494821257069414958846303994502755156888+w*(
      (-5682042538596623497205334405232328469072392406950601027253232444361)))))))))
lemma eval (w : Plot) (p : Point) : (check w).val p=val (w.val p) := by
  norm_num [val,check,Plot.plus,Plot.times,Plot.neg,Plot.numeral]
lemma cont : Continuous val := by unfold val;fun_prop
lemma identity (w : ℝ) : pathI.test capI w=val w/9000000000000000000000000000000000000000000000000000000000000000000000000 := by
  simp only [test,capI,low,aLo,pathI,val]
  ring

def cell0 := check (0+(Plot.frac 1 2)*Plot.X)
lemma clear0 : cell0.OK radix := by decide +kernel
lemma step0 : Pass val (0) (1/2) := by
  apply piece cont clear0 (y:=1/2) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell0,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell1 := check ((Plot.frac 1 2)+(Plot.frac 1 4)*Plot.X)
lemma clear1 : cell1.OK radix := by decide +kernel
lemma step1 : Pass val (1/2) (3/4) := by
  apply piece cont clear1 (y:=1/4) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell1,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell2 := check ((Plot.frac 3 4)+(Plot.frac 1 8)*Plot.X)
lemma clear2 : cell2.OK radix := by decide +kernel
lemma step2 : Pass val (3/4) (7/8) := by
  apply piece cont clear2 (y:=1/8) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell2,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell3 := check ((Plot.frac 7 8)+(Plot.frac 1 16)*Plot.X)
lemma clear3 : cell3.OK radix := by decide +kernel
lemma step3 : Pass val (7/8) (15/16) := by
  apply piece cont clear3 (y:=1/16) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell3,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell4 := check ((Plot.frac 15 16)+(Plot.frac 1 64)*Plot.X)
lemma clear4 : cell4.OK radix := by decide +kernel
lemma step4 : Pass val (15/16) (61/64) := by
  apply piece cont clear4 (y:=1/64) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell4,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell5 := check ((Plot.frac 61 64)+(Plot.frac 1 64)*Plot.X)
lemma clear5 : cell5.OK radix := by decide +kernel
lemma step5 : Pass val (61/64) (31/32) := by
  apply piece cont clear5 (y:=1/64) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell5,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell6 := check ((Plot.frac 31 32)+(Plot.frac 1 32)*Plot.X)
lemma clear6 : cell6.OK radix := by decide +kernel
lemma step6 : Pass val (31/32) (1) := by
  apply piece cont clear6 (y:=1/32) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell6,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

lemma result (w : ℝ) (hw : w∈Icc (0:ℝ) (1)) :
    0≤pathI.test capI w := by
  have ht : Pass val (0) (1) := (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append step0 step1) step2) step3) step4) step5) step6)
  rw [identity]
  exact div_nonneg (ht w hw) (by norm_num)
end StageObsI
end Curve

end PL01.Family.Coin.Noise
