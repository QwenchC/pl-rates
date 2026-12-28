import Papers.NoiseArcI
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
namespace Curve
namespace StagePreI
open BoxProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def val (w : ℝ) : ℝ := 9207354311+w*(
      (-28263545861)+w*(
      (-4740651057)))
def check (w : Plot) : Plot := 9207354311+w*(
      (-28263545861)+w*(
      (-4740651057)))
lemma eval (w : Plot) (p : Point) : (check w).val p=val (w.val p) := by
  norm_num [val,check,Plot.plus,Plot.times,Plot.neg,Plot.numeral]
lemma cont : Continuous val := by unfold val;fun_prop
lemma identity (w : ℝ) : pathI.pre w=val w/100000000000 := by
  simp only [pre,pathI,val]
  ring

def cell0 := check (0+(Plot.frac 1 4)*Plot.X)
lemma clear0 : cell0.OK radix := by decide +kernel
lemma step0 : Pass val (0) (1/4) := by
  apply piece cont clear0 (y:=1/4) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell0,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

lemma result (w : ℝ) (hw : w∈Icc (0:ℝ) (1/4)) :
    0≤pathI.pre w := by
  have ht : Pass val (0) (1/4) := step0
  rw [identity]
  exact div_nonneg (ht w hw) (by norm_num)
end StagePreI
end Curve

end PL01.Family.Coin.Noise
