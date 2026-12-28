import Papers.StampData067
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C067
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma checkR : Box (fun x _ => poly x cert.R) 0 1 0 1 :=
  (cutX (f:=(fun x _ => poly x cert.R)) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutX (f:=(fun x _ => poly x cert.R)) (i₁:=0) (m:=2) (i₂:=0) (n:=1) ((sum_fit cert.R).cert (i₁:=0) (m:=4) (i₂:=0) (n:=1) (g:=⟨386,22,1⟩) (by decide) (by decide) (by decide +kernel))
      ((sum_fit cert.R).cert (i₁:=1) (m:=4) (i₂:=0) (n:=1) (g:=⟨386,22,1⟩) (by decide) (by decide) (by decide +kernel)))
      ((sum_fit cert.R).cert (i₁:=1) (m:=2) (i₂:=0) (n:=1) (g:=⟨365,22,1⟩) (by decide) (by decide) (by decide +kernel)))

lemma checkL : Box (fun x _ => poly x cert.L) 0 1 0 1 :=
  (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=0) (m:=1) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=0) (m:=2) (i₂:=0) (n:=1) (g:=⟨370,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=1) (m:=2) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=2) (m:=4) (i₂:=0) (n:=1) (g:=⟨392,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=3) (m:=4) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=6) (m:=8) (i₂:=0) (n:=1) (g:=⟨414,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=7) (m:=8) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=14) (m:=16) (i₂:=0) (n:=1) (g:=⟨436,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=15) (m:=16) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=30) (m:=32) (i₂:=0) (n:=1) (g:=⟨458,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=31) (m:=32) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=62) (m:=64) (i₂:=0) (n:=1) (g:=⟨480,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=63) (m:=64) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=126) (m:=128) (i₂:=0) (n:=1) (g:=⟨502,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=127) (m:=128) (i₂:=0) (n:=1) (cutX (f:=(fun x _ => poly x cert.L)) (i₁:=254) (m:=256) (i₂:=0) (n:=1) ((sum_fit cert.L).cert (i₁:=508) (m:=512) (i₂:=0) (n:=1) (g:=⟨546,23,1⟩) (by decide) (by decide) (by decide +kernel))
      ((sum_fit cert.L).cert (i₁:=509) (m:=512) (i₂:=0) (n:=1) (g:=⟨546,23,1⟩) (by decide) (by decide) (by decide +kernel)))
      ((sum_fit cert.L).cert (i₁:=255) (m:=256) (i₂:=0) (n:=1) (g:=⟨524,23,1⟩) (by decide) (by decide) (by decide +kernel))))))))))

lemma checkE : Box (fun x _ => poly x cert.E) 0 1 0 1 :=
  (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=0) (m:=2) (i₂:=0) (n:=1) ((sum_fit cert.E).cert (i₁:=0) (m:=4) (i₂:=0) (n:=1) (g:=⟨392,23,1⟩) (by decide) (by decide) (by decide +kernel))
      ((sum_fit cert.E).cert (i₁:=1) (m:=4) (i₂:=0) (n:=1) (g:=⟨392,23,1⟩) (by decide) (by decide) (by decide +kernel)))
      (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=1) (m:=2) (i₂:=0) (n:=1) ((sum_fit cert.E).cert (i₁:=2) (m:=4) (i₂:=0) (n:=1) (g:=⟨392,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=3) (m:=4) (i₂:=0) (n:=1) (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=6) (m:=8) (i₂:=0) (n:=1) ((sum_fit cert.E).cert (i₁:=12) (m:=16) (i₂:=0) (n:=1) (g:=⟨436,23,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=13) (m:=16) (i₂:=0) (n:=1) ((sum_fit cert.E).cert (i₁:=26) (m:=32) (i₂:=0) (n:=1) (g:=⟨458,23,1⟩) (by decide) (by decide) (by decide +kernel))
      ((sum_fit cert.E).cert (i₁:=27) (m:=32) (i₂:=0) (n:=1) (g:=⟨458,23,1⟩) (by decide) (by decide) (by decide +kernel))))
      (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=7) (m:=8) (i₂:=0) (n:=1) (cutX (f:=(fun x _ => poly x cert.E)) (i₁:=14) (m:=16) (i₂:=0) (n:=1) ((sum_fit cert.E).cert (i₁:=28) (m:=32) (i₂:=0) (n:=1) (g:=⟨458,23,1⟩) (by decide) (by decide) (by decide +kernel))
      ((sum_fit cert.E).cert (i₁:=29) (m:=32) (i₂:=0) (n:=1) (g:=⟨458,23,1⟩) (by decide) (by decide) (by decide +kernel)))
      ((sum_fit cert.E).cert (i₁:=15) (m:=16) (i₂:=0) (n:=1) (g:=⟨436,23,1⟩) (by decide) (by decide) (by decide +kernel))))))

theorem use_boxes (hc : Box cert.path.chord 0 1 0 1) : cert.path.Good := by
  apply cert.establish (by decide +kernel) (by decide +kernel) _ _ _ _ _ hc
  · exact fun x h => rectangle checkL x h 0 ⟨le_rfl,zero_le_one⟩
  · exact fun x h => rectangle checkR x h 0 ⟨le_rfl,zero_le_one⟩
  · exact fun x h => rectangle checkE x h 0 ⟨le_rfl,zero_le_one⟩
  · norm_num [cert,poly]
  · norm_num [cert,poly]

end PL01.Family.Coin.Noise.Stamp.C067
