import Papers.StampData094
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C094
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma cell45 : Box cert.path.chord 237 256 125 128 :=
  fitting.cert (g:=⟨1372,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell46 : Box cert.path.chord 119 128 62 64 :=
  fitting.cert (g:=⟨1268,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell47 : Box cert.path.chord 236 256 126 128 :=
  fitting.cert (g:=⟨1372,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell48 : Box cert.path.chord 237 256 126 128 :=
  fitting.cert (g:=⟨1372,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell49 : Box cert.path.chord 118 128 127 128 :=
  fitting.cert (g:=⟨1320,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell50 : Box cert.path.chord 119 128 63 64 :=
  fitting.cert (g:=⟨1268,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell51 : Box cert.path.chord 15 16 14 16 :=
  fitting.cert (g:=⟨1008,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell52 : Box cert.path.chord 15 16 15 16 :=
  fitting.cert (g:=⟨1008,52,52⟩) (by decide) (by decide) (by decide +kernel)


end PL01.Family.Coin.Noise.Stamp.C094
