import Papers.StampData094
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C094
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma cell15 : Box cert.path.chord 3 4 2 4 :=
  fitting.cert (g:=⟨800,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell16 : Box cert.path.chord 6 8 3 4 :=
  fitting.cert (g:=⟨852,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell17 : Box cert.path.chord 7 8 6 8 :=
  fitting.cert (g:=⟨904,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell18 : Box cert.path.chord 28 32 14 16 :=
  fitting.cert (g:=⟨1060,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell19 : Box cert.path.chord 29 32 28 32 :=
  fitting.cert (g:=⟨1112,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell20 : Box cert.path.chord 58 64 29 32 :=
  fitting.cert (g:=⟨1164,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell21 : Box cert.path.chord 118 128 58 64 :=
  fitting.cert (g:=⟨1268,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell22 : Box cert.path.chord 119 128 58 64 :=
  fitting.cert (g:=⟨1268,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell23 : Box cert.path.chord 118 128 118 128 :=
  fitting.cert (g:=⟨1320,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell24 : Box cert.path.chord 236 256 119 128 :=
  fitting.cert (g:=⟨1372,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell25 : Box cert.path.chord 237 256 119 128 :=
  fitting.cert (g:=⟨1372,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell26 : Box cert.path.chord 119 128 59 64 :=
  fitting.cert (g:=⟨1268,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell27 : Box cert.path.chord 28 32 15 16 :=
  fitting.cert (g:=⟨1060,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell28 : Box cert.path.chord 58 64 30 32 :=
  fitting.cert (g:=⟨1164,52,52⟩) (by decide) (by decide) (by decide +kernel)

lemma cell29 : Box cert.path.chord 236 256 120 128 :=
  fitting.cert (g:=⟨1372,52,52⟩) (by decide) (by decide) (by decide +kernel)


end PL01.Family.Coin.Noise.Stamp.C094
