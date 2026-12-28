import Papers.StampTest067
import Papers.StampDivide
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C067
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma baseFit : Fit (univar (cert.path.base expense)) (sheet (fun X => cert.height X (Plot.frac 3057204544740633 12500000000000000))) := by
  apply fit_one
  · unfold Curve.base; simp only [Rule.path];fun_prop
  intro X p
  rw [cert.val_height (by decide +kernel) (by decide +kernel),Plot.fraction 3057204544740633 _ (by decide : 12500000000000000≠0)]
  congr 1
  

lemma baseCheck : Box (univar (cert.path.base expense)) 0 1 0 1 :=
  (cutX (f:=(univar (cert.path.base expense))) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.base expense))) (i₁:=0) (m:=2) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.base expense))) (i₁:=0) (m:=4) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.base expense))) (i₁:=0) (m:=8) (i₂:=0) (n:=1) (baseFit.cert (i₁:=0) (m:=16) (i₂:=0) (n:=1) (g:=⟨1910,49,1⟩) (by decide) (by decide) (by decide +kernel))
      (baseFit.cert (i₁:=1) (m:=16) (i₂:=0) (n:=1) (g:=⟨1910,49,1⟩) (by decide) (by decide) (by decide +kernel)))
      (baseFit.cert (i₁:=1) (m:=8) (i₂:=0) (n:=1) (g:=⟨1865,49,1⟩) (by decide) (by decide) (by decide +kernel)))
      (cutX (f:=(univar (cert.path.base expense))) (i₁:=1) (m:=4) (i₂:=0) (n:=1) (baseFit.cert (i₁:=2) (m:=8) (i₂:=0) (n:=1) (g:=⟨1865,49,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(univar (cert.path.base expense))) (i₁:=3) (m:=8) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.base expense))) (i₁:=6) (m:=16) (i₂:=0) (n:=1) (baseFit.cert (i₁:=12) (m:=32) (i₂:=0) (n:=1) (g:=⟨1955,49,1⟩) (by decide) (by decide) (by decide +kernel))
      (baseFit.cert (i₁:=13) (m:=32) (i₂:=0) (n:=1) (g:=⟨1955,49,1⟩) (by decide) (by decide) (by decide +kernel)))
      (baseFit.cert (i₁:=7) (m:=16) (i₂:=0) (n:=1) (g:=⟨1910,49,1⟩) (by decide) (by decide) (by decide +kernel)))))
      (baseFit.cert (i₁:=1) (m:=2) (i₂:=0) (n:=1) (g:=⟨1775,49,1⟩) (by decide) (by decide) (by decide +kernel)))

theorem lower_slope : 2902763561506/100000000000 < slope := by
  apply safe_bound.2.trans_le
  apply ray pays (by norm_num [expense])
  intro w hw
  rw [wall_far]
  exact certify baseCheck hw

end PL01.Family.Coin.Noise.Stamp.C067
