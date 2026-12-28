import Papers.CapSufficient
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

def leftA : ℝ := 1.206005571956762671262
def rightA : ℝ := 1.206005571956762671265
def lowE : ℝ := 0.35675382578647846397
def highE : ℝ := 0.35675382578647846398

set_option maxHeartbeats 2000000
set_option maxRecDepth 1600
lemma leftA_sin : 0.9341984306274074306572 ≤ sin leftA := by
  apply le_trans _ (sin_odd (n:=11) (by norm_num) (by norm_num [leftA]))
  norm_num [ts,term,leftA,Nat.factorial]
lemma leftA_cos : 0.3567538257864784639755 ≤ cos leftA := by
  apply le_trans _ (cos_odd (n:=11) (by norm_num) (by norm_num [leftA]))
  norm_num [tc,term,leftA,Nat.factorial]
lemma leftA_cut : cos leftA<highE := by
  apply lt_of_le_of_lt (cos_even (n:=12) (by norm_num) (by norm_num [leftA]))
  norm_num [tc,term,leftA,highE,Nat.factorial]
lemma rightA_sin : sin rightA ≤ 0.9341984306274074306585 := by
  apply le_trans (sin_even (n:=12) (by norm_num) (by norm_num [rightA]))
  norm_num [ts,term,rightA,Nat.factorial]
lemma rightA_cos : cos rightA ≤ 0.3567538257864784639731 := by
  apply le_trans (cos_even (n:=12) (by norm_num) (by norm_num [rightA]))
  norm_num [tc,term,rightA,Nat.factorial]
lemma rightA_cut : lowE < cos rightA := by
  apply lt_of_lt_of_le _ (cos_odd (n:=11) (by norm_num) (by norm_num [rightA]))
  norm_num [tc,term,rightA,lowE,Nat.factorial]

end PL01.Family.Relative.Threshold
