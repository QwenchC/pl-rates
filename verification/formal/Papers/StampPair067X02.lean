import Papers.StampData067
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C067
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma cell30 : Box cert.path.chord 31 64 26 64 :=
  fitting.cert (g:=⟨1056,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell31 : Box cert.path.chord 31 64 27 64 :=
  fitting.cert (g:=⟨1056,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell32 : Box cert.path.chord 7 16 7 16 :=
  fitting.cert (g:=⟨888,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell33 : Box cert.path.chord 0 4 1 2 :=
  fitting.cert (g:=⟨678,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell34 : Box cert.path.chord 1 4 1 2 :=
  fitting.cert (g:=⟨678,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell35 : Box cert.path.chord 4 8 0 8 :=
  fitting.cert (g:=⟨804,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell36 : Box cert.path.chord 4 8 1 8 :=
  fitting.cert (g:=⟨804,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell37 : Box cert.path.chord 5 8 0 4 :=
  fitting.cert (g:=⟨762,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell38 : Box cert.path.chord 4 8 2 8 :=
  fitting.cert (g:=⟨804,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell39 : Box cert.path.chord 16 32 12 32 :=
  fitting.cert (g:=⟨972,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell40 : Box cert.path.chord 32 64 26 64 :=
  fitting.cert (g:=⟨1056,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell41 : Box cert.path.chord 32 64 27 64 :=
  fitting.cert (g:=⟨1056,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell42 : Box cert.path.chord 33 64 26 64 :=
  fitting.cert (g:=⟨1056,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell43 : Box cert.path.chord 33 64 27 64 :=
  fitting.cert (g:=⟨1056,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell44 : Box cert.path.chord 17 32 12 32 :=
  fitting.cert (g:=⟨972,42,42⟩) (by decide) (by decide) (by decide +kernel)


end PL01.Family.Coin.Noise.Stamp.C067
