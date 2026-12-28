import Papers.CapLink
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

open BoxProof Plot
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

theorem early_sign (hw : 0<w) (hw' : w<5/2) (ht : 0<t) (ht' : t<1/4) :
    0<early w t := by
  have hx : w*2/5<1 := by linarith only [hw']
  have h := Plot.pos (u:=w*2/5) (by positivity) hx (v:=t*4) (by positivity)
    (by linarith only [ht']) le_rfl zero_lt_one checkA (by
      simpa [mon,unitX,Plot.lift,out] using div_pos (by positivity : 0<w*2/5) (sub_pos.mpr hx))
  norm_num [Proof.testA,val_early,Plot.times,Plot.fraction,Plot.xval,Plot.yval] at h
  convert h using 2
  ring

theorem late_sign (hw : 0<w) (hw' : w<5/2) (ht : 1/4≤t) (ht' : t<1/2) :
    0<late w t := by
  have h := Plot.pos (u:=w*2/5) (by positivity) (by linarith only [hw']) (v:=t*4-1)
    (by linarith only [ht]) (by linarith only [ht']) le_rfl zero_lt_one checkB (by simp [mon])
  norm_num [Proof.testB,val_late,Plot.plus,Plot.numeral,Plot.times,Plot.fraction,Plot.xval,Plot.yval] at h
  convert h using 2
  ring

end PL01.Family.Relative.Threshold
