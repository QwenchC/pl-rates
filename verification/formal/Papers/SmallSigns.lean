import Papers.TrigDiv
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

open BoxProof Plot
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

def rSmall : Radix := ⟨128,6,12⟩
lemma loS_pos (hw : 0≤w) (hw' : w<5/2) : 0<loS w := by
  have h0 : (Proof.loS (frac 5 2*X)).Hit rSmall 0 := by decide +kernel
  have h := Plot.pos (u:=w*2/5) (by positivity) (by linarith only [hw'])
    le_rfl zero_lt_one le_rfl zero_lt_one h0 (by simp [mon])
  norm_num [val_loS,Plot.times,Plot.fraction,Plot.xval] at h
  convert h using 2

lemma loW_pos (hw : 0≤w) (hw' : w<5/2) : 0<loW w := by
  have h0 : (Proof.loW (frac 5 2*X)).Hit rSmall 0 := by decide +kernel
  have h := Plot.pos (u:=w*2/5) (by positivity) (by linarith only [hw'])
    le_rfl zero_lt_one le_rfl zero_lt_one h0 (by simp [mon])
  norm_num [val_loW,Plot.times,Plot.fraction,Plot.xval] at h
  convert h using 2

lemma loD_pos (hw : 0≤w) (hw' : w<5/2) (ht : 0≤t) (ht' : t<1/2) : 0<loD w t := by
  have h0 : (Proof.loD (frac 5 2*X) (frac 1 2*Y)).Hit rSmall 0 := by decide +kernel
  have h := Plot.pos (u:=w*2/5) (by positivity) (by linarith only [hw'])
    (v:=t*2) (by positivity) (by linarith only [ht']) le_rfl zero_lt_one h0 (by simp [mon])
  norm_num [val_loD,Plot.times,Plot.fraction,Plot.xval,Plot.yval] at h
  convert h using 2
  ring

end PL01.Family.Relative.Threshold
