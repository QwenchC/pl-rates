import Papers.CapSeries
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

open BoxProof Proof
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
lemma blockA : (testA.compute big).d=(39,53,0) := by decide +kernel
lemma blockB : (testB.compute little).d=(31,46,0) := by decide +kernel
lemma checkB : testB.Hit little 0 := by decide +kernel
lemma checkA : testA.Hit big unitX := by decide +kernel

end PL01.Family.Relative.Threshold
