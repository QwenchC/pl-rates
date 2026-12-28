import Papers.AcornData
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
set_option maxHeartbeats 300000000
set_option maxRecDepth 64000
theorem entry0 : proves advice argPack (Upper.system 0) Pack.nil=true := by decide +kernel
theorem entry1 : proves advice argPack (Upper.system 1) Pack.nil=true := by decide +kernel
theorem entry2 : proves advice argPack (Upper.system 2) Pack.nil=true := by decide +kernel
theorem entry3 : proves advice argPack (Upper.system 3) Pack.nil=true := by decide +kernel
theorem entry4 : proves advice argPack (Upper.system 4) Pack.nil=true := by decide +kernel
theorem entry5 : proves advice argPack (Upper.system 5) Pack.nil=true := by decide +kernel
theorem match_returnQ : proves advice argPack (output 0) returnQ=true := by decide +kernel
theorem match_steps : proves advice argPack (output 1) steps=true := by decide +kernel
theorem match_carry : proves advice argPack (output 2) carry=true := by decide +kernel


end PL01.Family.TwoQuery.Slate.Expansion
