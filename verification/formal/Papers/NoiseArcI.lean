import Papers.NoisePiece
import Papers.NoiseRatesI
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
namespace Curve
set_option maxHeartbeats 3000000
def pathI : Curve :=
  ⟨1599120659/4000000000,fun w => (-15199263/50000000)+(-1422182641906060211/200000000000000000000)*w^1+1372300222166720907/200000000000000000000*w^2+(-1322417802427381603/600000000000000000000)*w^3,
    fun w => (1/10000000+0*w^1)*(1-w),
    fun w => (889357929/50000000000+(-826965617/50000000000)*w^1)*(1-w),
    fun w => 109207354311/100000000000+5857235307/50000000000*w^1+(-4740651057/100000000000)*w^2⟩

lemma goodI : pathI.Good := by
  refine ⟨by norm_num [pathI],?_,by norm_num [pathI],?_⟩
  · intro w hw
    have h := sub_nonneg.mpr hw.2
    have hp := hw.1
    have hs : w^2≤1 := by nlinarith only [hw.1,hw.2]
    simp only [pathI]
    exact ⟨mul_nonneg (by linarith only [hw.2]) h,
      by linarith only [hp,hs],mul_nonneg (by linarith only [hw.2]) h⟩
  intro x hx y hy
  have id : pathI.chord x y=(x-y)^2*(1372308217770015907/200000000000000000000+(-1322417802427381603/600000000000000000000)*x+(-1322417802427381603/300000000000000000000)*y-(5857235307/50000000000+(-4740651057/100000000000)*(x+y))^2/2) := by
    simp only [chord,pathI]
    ring
  rw [id]
  apply mul_nonneg (sq_nonneg _)
  exact quad_pos (a:=1372308217770015907/200000000000000000000) (b:=(-1322417802427381603/600000000000000000000)) (c:=(-1322417802427381603/300000000000000000000)) (d:=5857235307/50000000000) (e:=(-4740651057/100000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hy

lemma endI : capI.tail ≤ pathI.low 1 := by
  norm_num [capI,low,pathI,aLo]
end Curve

end PL01.Family.Coin.Noise
