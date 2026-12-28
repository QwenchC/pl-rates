import Papers.StampData067
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C067
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma cell120 : Box cert.path.chord 254 256 98 128 :=
  fitting.cert (g:=⟨1182,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell121 : Box cert.path.chord 255 256 98 128 :=
  fitting.cert (g:=⟨1182,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell122 : Box cert.path.chord 127 128 99 128 :=
  fitting.cert (g:=⟨1140,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell123 : Box cert.path.chord 31 32 25 32 :=
  fitting.cert (g:=⟨972,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell124 : Box cert.path.chord 15 16 13 16 :=
  fitting.cert (g:=⟨888,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell125 : Box cert.path.chord 14 16 7 8 :=
  fitting.cert (g:=⟨846,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell126 : Box cert.path.chord 15 16 14 16 :=
  fitting.cert (g:=⟨888,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell127 : Box cert.path.chord 30 32 15 16 :=
  fitting.cert (g:=⟨930,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell128 : Box cert.path.chord 62 64 30 32 :=
  fitting.cert (g:=⟨1014,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell129 : Box cert.path.chord 126 128 60 64 :=
  fitting.cert (g:=⟨1098,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell130 : Box cert.path.chord 127 128 120 128 :=
  fitting.cert (g:=⟨1140,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell131 : Box cert.path.chord 254 256 121 128 :=
  fitting.cert (g:=⟨1182,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell132 : Box cert.path.chord 255 256 242 256 :=
  fitting.cert (g:=⟨1224,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell133 : Box cert.path.chord 255 256 243 256 :=
  fitting.cert (g:=⟨1224,42,42⟩) (by decide) (by decide) (by decide +kernel)

lemma cell134 : Box cert.path.chord 126 128 61 64 :=
  fitting.cert (g:=⟨1098,42,42⟩) (by decide) (by decide) (by decide +kernel)


end PL01.Family.Coin.Noise.Stamp.C067
