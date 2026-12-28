import Papers.NoisePiece
import Papers.NoiseRatesR
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
namespace Curve
set_option maxHeartbeats 3000000
def pathR : Curve :=
  ⟨13925535083/50000000000,fun w => 4739273/20000000+67628325892385894697/1250000000000000000000*w^1+(-89262589686339267409/2000000000000000000000)*w^2+175799644862152758257/15000000000000000000000*w^3,
    fun w => (2456418977/12500000000+(-12849904159/100000000000)*w^1)*(1-w),
    fun w => (11282459/5000000000+(-11281959/5000000000)*w^1)*(1-w),
    fun w => 2575029937/25000000000+1400844151/5000000000*w^1+(-7126837873/100000000000)*w^2⟩

lemma goodR : pathR.Good := by
  refine ⟨by norm_num [pathR],?_,by norm_num [pathR],?_⟩
  · intro w hw
    have h := sub_nonneg.mpr hw.2
    have hp := hw.1
    have hs : w^2≤1 := by nlinarith only [hw.1,hw.2]
    simp only [pathR]
    exact ⟨mul_nonneg (by linarith only [hw.2]) h,
      by linarith only [hp,hs],mul_nonneg (by linarith only [hw.2]) h⟩
  intro x hx y hy
  have id : pathR.chord x y=(x-y)^2*(91776362442231080961/2000000000000000000000+(-180512864337936786167/7500000000000000000000)*x+(-185226083813720814077/15000000000000000000000)*y-(1400844151/5000000000+(-7126837873/100000000000)*(x+y))^2/2) := by
    simp only [chord,pathR]
    ring
  rw [id]
  apply mul_nonneg (sq_nonneg _)
  exact quad_pos (a:=91776362442231080961/2000000000000000000000) (b:=(-180512864337936786167/7500000000000000000000)) (c:=(-185226083813720814077/15000000000000000000000)) (d:=1400844151/5000000000) (e:=(-7126837873/100000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hy

lemma endR : capR.tail ≤ pathR.low 1 := by
  norm_num [capR,low,pathR,aLo]
end Curve

end PL01.Family.Coin.Noise
