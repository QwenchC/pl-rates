import Papers.StampData067
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C067
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma cell0 : Box cert.path.chord 0 16 0 16 :=
  fitting.cert (g:=⟨888,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell1 : Box cert.path.chord 0 16 1 16 :=
  fitting.cert (g:=⟨888,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell2 : Box cert.path.chord 1 16 0 16 :=
  fitting.cert (g:=⟨888,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell3 : Box cert.path.chord 1 16 1 16 :=
  fitting.cert (g:=⟨888,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell4 : Box cert.path.chord 0 8 1 8 :=
  fitting.cert (g:=⟨804,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell5 : Box cert.path.chord 1 8 0 4 :=
  fitting.cert (g:=⟨762,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell6 : Box cert.path.chord 0 8 1 4 :=
  fitting.cert (g:=⟨762,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell7 : Box cert.path.chord 1 8 1 4 :=
  fitting.cert (g:=⟨762,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell8 : Box cert.path.chord 2 8 0 4 :=
  fitting.cert (g:=⟨762,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell9 : Box cert.path.chord 3 8 0 8 :=
  fitting.cert (g:=⟨804,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell10 : Box cert.path.chord 3 8 1 8 :=
  fitting.cert (g:=⟨804,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell11 : Box cert.path.chord 2 8 1 4 :=
  fitting.cert (g:=⟨762,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell12 : Box cert.path.chord 3 8 2 8 :=
  fitting.cert (g:=⟨804,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell13 : Box cert.path.chord 12 32 6 16 :=
  fitting.cert (g:=⟨930,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell14 : Box cert.path.chord 13 32 12 32 :=
  fitting.cert (g:=⟨972,42,42⟩) (by decide) (by decide) (by decide +kernel)


end PL01.Family.Coin.Noise.Stamp.C067
