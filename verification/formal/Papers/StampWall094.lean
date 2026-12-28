import Papers.StampTest094
import Papers.StampDivide
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C094
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
lemma baseFit : Fit (univar (cert.path.base (1-aHi))) (sheet (fun X => cert.height X (Plot.frac 5857864376269 20000000000000))) := by
  apply fit_one
  · unfold Curve.base; simp only [Rule.path];fun_prop
  intro X p
  rw [cert.val_height (by decide +kernel) (by decide +kernel),Plot.fraction 5857864376269 _ (by decide : 20000000000000≠0)]
  congr 1
  norm_num [aHi]

lemma baseCheck : Box (univar (cert.path.base (1-aHi))) 0 1 0 1 :=
  (cutX (f:=(univar (cert.path.base (1-aHi)))) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.base (1-aHi)))) (i₁:=0) (m:=2) (i₂:=0) (n:=1) (baseFit.cert (i₁:=0) (m:=4) (i₂:=0) (n:=1) (g:=⟨1880,59,1⟩) (by decide) (by decide) (by decide +kernel))
      (baseFit.cert (i₁:=1) (m:=4) (i₂:=0) (n:=1) (g:=⟨1880,59,1⟩) (by decide) (by decide) (by decide +kernel)))
      (baseFit.cert (i₁:=1) (m:=2) (i₂:=0) (n:=1) (g:=⟨1825,59,1⟩) (by decide) (by decide) (by decide +kernel)))

lemma preFit : Fit (univar (fun t => cert.path.pre (t/16)))
    (sheet (fun X => cert.shift (Plot.frac 1 16*X))) := by
  apply fit_one
  · simp only [pre,Rule.path];fun_prop
  intro X p
  rw [cert.val_shift (by decide +kernel) (by decide +kernel),Plot.times,
    Plot.fraction 1 _ (by decide : 16≠0),Nat.cast_one,Nat.cast_ofNat,one_div,inv_mul_eq_div]

lemma postFit : Fit (univar (fun t => cert.path.post ((1+15*t)/16)))
    (sheet (fun X => cert.discriminant (Plot.frac 1 16*(1+15*X)))) := by
  apply fit_one
  · simp only [post,Curve.base,pre,Rule.path];fun_prop
  intro X p
  rw [cert.val_discriminant (by decide +kernel) (by decide +kernel),Plot.times,
    Plot.fraction 1 _ (by decide : 16≠0),Nat.cast_one,Nat.cast_ofNat,one_div,inv_mul_eq_div,
    Plot.plus,Plot.times,Plot.numeral,Plot.numeral]
  norm_num

lemma preCheck : Box (univar (fun t => cert.path.pre (t/16))) 0 1 0 1 :=
  (preFit.cert (i₁:=0) (m:=1) (i₂:=0) (n:=1) (g:=⟨1674,35,1⟩) (by decide) (by decide) (by decide +kernel))

lemma postCheck : Box (univar (fun t => cert.path.post ((1+15*t)/16))) 0 1 0 1 :=
  (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=0) (m:=2) (i₂:=0) (n:=1) (postFit.cert (i₁:=0) (m:=4) (i₂:=0) (n:=1) (g:=⟨1886,60,1⟩) (by decide) (by decide) (by decide +kernel))
      (postFit.cert (i₁:=1) (m:=4) (i₂:=0) (n:=1) (g:=⟨1886,60,1⟩) (by decide) (by decide) (by decide +kernel)))
      (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=1) (m:=2) (i₂:=0) (n:=1) (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=2) (m:=4) (i₂:=0) (n:=1) (postFit.cert (i₁:=4) (m:=8) (i₂:=0) (n:=1) (g:=⟨1942,60,1⟩) (by decide) (by decide) (by decide +kernel))
      (postFit.cert (i₁:=5) (m:=8) (i₂:=0) (n:=1) (g:=⟨1942,60,1⟩) (by decide) (by decide) (by decide +kernel)))
      (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=3) (m:=4) (i₂:=0) (n:=1) (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=6) (m:=8) (i₂:=0) (n:=1) (postFit.cert (i₁:=12) (m:=16) (i₂:=0) (n:=1) (g:=⟨1998,60,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=13) (m:=16) (i₂:=0) (n:=1) (postFit.cert (i₁:=26) (m:=32) (i₂:=0) (n:=1) (g:=⟨2054,60,1⟩) (by decide) (by decide) (by decide +kernel))
      (postFit.cert (i₁:=27) (m:=32) (i₂:=0) (n:=1) (g:=⟨2054,60,1⟩) (by decide) (by decide) (by decide +kernel))))
      (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=7) (m:=8) (i₂:=0) (n:=1) (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=14) (m:=16) (i₂:=0) (n:=1) (postFit.cert (i₁:=28) (m:=32) (i₂:=0) (n:=1) (g:=⟨2054,60,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=29) (m:=32) (i₂:=0) (n:=1) (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=58) (m:=64) (i₂:=0) (n:=1) (postFit.cert (i₁:=116) (m:=128) (i₂:=0) (n:=1) (g:=⟨2166,60,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(univar (fun t => cert.path.post ((1+15*t)/16)))) (i₁:=117) (m:=128) (i₂:=0) (n:=1) (postFit.cert (i₁:=234) (m:=256) (i₂:=0) (n:=1) (g:=⟨2222,60,1⟩) (by decide) (by decide) (by decide +kernel))
      (postFit.cert (i₁:=235) (m:=256) (i₂:=0) (n:=1) (g:=⟨2222,60,1⟩) (by decide) (by decide) (by decide +kernel))))
      (postFit.cert (i₁:=59) (m:=64) (i₂:=0) (n:=1) (g:=⟨2110,60,1⟩) (by decide) (by decide) (by decide +kernel))))
      (postFit.cert (i₁:=15) (m:=16) (i₂:=0) (n:=1) (g:=⟨1998,60,1⟩) (by decide) (by decide) (by decide +kernel))))))

theorem lower_threshold : 164286686389/10000000000 < threshold := by
  apply lt_of_lt_of_le _ (initial_of_curve pays (fun _ hw _ hy =>
    support good baseCheck preCheck postCheck hw hy))
  norm_num [level]

end PL01.Family.Coin.Noise.Stamp.C094
