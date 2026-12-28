import Papers.NoiseArcR
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
namespace Curve
namespace StageObsR
open BoxProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def val (w : ℝ) : ℝ := 3212795107042894262194699210017660508435355744628491338670068326252820224+w*(
      (-11307344874693277014719339225306876663810112758784125992786971105064872960)+w*(
      11714551525762459939922345564491488956975694076129141032088312117061493504+w*(
      (-2929561919822769429677724954638392265216557387561108549249764661567077120)+w*(
      (-10160297659980951532139454970806058908414526702108785671569597538607456)+w*(
      (-36220237141341651899299900560230180001471761910525134938814743696322880)+w*(
      (-11183411713183242291226016808410879983962191168064301471281152726316496)+w*(
      1234355698874443125405909088661665805663682411230574723322363952022960+w*(
      (-29022848804874552520091037692066497854266665443578981903823892915401)))))))))
def check (w : Plot) : Plot := 3212795107042894262194699210017660508435355744628491338670068326252820224+w*(
      (-11307344874693277014719339225306876663810112758784125992786971105064872960)+w*(
      11714551525762459939922345564491488956975694076129141032088312117061493504+w*(
      (-2929561919822769429677724954638392265216557387561108549249764661567077120)+w*(
      (-10160297659980951532139454970806058908414526702108785671569597538607456)+w*(
      (-36220237141341651899299900560230180001471761910525134938814743696322880)+w*(
      (-11183411713183242291226016808410879983962191168064301471281152726316496)+w*(
      1234355698874443125405909088661665805663682411230574723322363952022960+w*(
      (-29022848804874552520091037692066497854266665443578981903823892915401)))))))))
lemma eval (w : Plot) (p : Point) : (check w).val p=val (w.val p) := by
  norm_num [val,check,Plot.plus,Plot.times,Plot.neg,Plot.numeral]
lemma cont : Continuous val := by unfold val;fun_prop
lemma identity (w : ℝ) : pathR.test capR w=val w/9000000000000000000000000000000000000000000000000000000000000000000000000 := by
  simp only [test,capR,low,aLo,pathR,val]
  ring

def cell0 := check (0+(Plot.frac 1 2)*Plot.X)
lemma clear0 : cell0.OK radix := by decide +kernel
lemma step0 : Pass val (0) (1/2) := by
  apply piece cont clear0 (y:=1/2) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell0,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell1 := check ((Plot.frac 1 2)+(Plot.frac 1 8)*Plot.X)
lemma clear1 : cell1.OK radix := by decide +kernel
lemma step1 : Pass val (1/2) (5/8) := by
  apply piece cont clear1 (y:=1/8) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell1,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell2 := check ((Plot.frac 5 8)+(Plot.frac 1 128)*Plot.X)
lemma clear2 : cell2.OK radix := by decide +kernel
lemma step2 : Pass val (5/8) (81/128) := by
  apply piece cont clear2 (y:=1/128) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell2,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell3 := check ((Plot.frac 81 128)+(Plot.frac 1 128)*Plot.X)
lemma clear3 : cell3.OK radix := by decide +kernel
lemma step3 : Pass val (81/128) (41/64) := by
  apply piece cont clear3 (y:=1/128) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell3,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell4 := check ((Plot.frac 41 64)+(Plot.frac 1 64)*Plot.X)
lemma clear4 : cell4.OK radix := by decide +kernel
lemma step4 : Pass val (41/64) (21/32) := by
  apply piece cont clear4 (y:=1/64) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell4,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell5 := check ((Plot.frac 21 32)+(Plot.frac 1 32)*Plot.X)
lemma clear5 : cell5.OK radix := by decide +kernel
lemma step5 : Pass val (21/32) (11/16) := by
  apply piece cont clear5 (y:=1/32) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell5,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell6 := check ((Plot.frac 11 16)+(Plot.frac 1 16)*Plot.X)
lemma clear6 : cell6.OK radix := by decide +kernel
lemma step6 : Pass val (11/16) (3/4) := by
  apply piece cont clear6 (y:=1/16) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell6,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

def cell7 := check ((Plot.frac 3 4)+(Plot.frac 1 4)*Plot.X)
lemma clear7 : cell7.OK radix := by decide +kernel
lemma step7 : Pass val (3/4) (1) := by
  apply piece cont clear7 (y:=1/4) (by norm_num) (by norm_num)
  intro x y z
  norm_num [cell7,eval,Plot.plus,Plot.times,Plot.fraction,Plot.numeral,Plot.xval]

lemma result (w : ℝ) (hw : w∈Icc (0:ℝ) (1)) :
    0≤pathR.test capR w := by
  have ht : Pass val (0) (1) := (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append (Curve.append step0 step1) step2) step3) step4) step5) step6) step7)
  rw [identity]
  exact div_nonneg (ht w hw) (by norm_num)
end StageObsR
end Curve

end PL01.Family.Coin.Noise
