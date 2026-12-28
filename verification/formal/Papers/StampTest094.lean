import Papers.StampGood094
import Papers.StampRate094
import Papers.StampPoles
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C094
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def testP (A : Plot) :=
  (Plot.frac 2753633169352727656508699 1000000000000000000000000)+(Plot.frac 778845074779807423045737 200000000000000000000000)*cert.V A^2-
    (cert.lower A-(Plot.frac 829703737690859094352789 500000000000000000000000)-(Plot.frac 27250193574263594342411 31250000000000000000000)*cert.V A)^2

lemma testFit : Fit (univar (cert.path.test bound)) (sheet testP) := by
  apply fit_one
  · unfold Curve.test; simp only [low,Rule.path];fun_prop
  intro X p
  simp only [testP,Plot.times,Plot.plus,Plot.minus,Plot.pow,
    cert.val_lower (by decide +kernel) (by decide +kernel),cert.val_V (by decide +kernel),
    Plot.fraction 829703737690859094352789 _ (by decide : 500000000000000000000000≠0),
    Plot.fraction 27250193574263594342411 _ (by decide : 31250000000000000000000≠0),
    Plot.fraction 2753633169352727656508699 _ (by decide : 1000000000000000000000000≠0),
    Plot.fraction 778845074779807423045737 _ (by decide : 200000000000000000000000≠0),Nat.cast_ofNat,test,bound]

lemma checks : Box (univar (cert.path.test bound)) 0 1 0 1 :=
  (cutX (f:=(univar (cert.path.test bound))) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.test bound))) (i₁:=0) (m:=2) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.test bound))) (i₁:=0) (m:=4) (i₂:=0) (n:=1) (testFit.cert (i₁:=0) (m:=8) (i₂:=0) (n:=1) (g:=⟨2271,107,1⟩) (by decide) (by decide) (by decide +kernel))
      (testFit.cert (i₁:=1) (m:=8) (i₂:=0) (n:=1) (g:=⟨2271,107,1⟩) (by decide) (by decide) (by decide +kernel)))
      (testFit.cert (i₁:=1) (m:=4) (i₂:=0) (n:=1) (g:=⟨2168,107,1⟩) (by decide) (by decide) (by decide +kernel)))
      (cutX (f:=(univar (cert.path.test bound))) (i₁:=1) (m:=2) (i₂:=0) (n:=1) (testFit.cert (i₁:=2) (m:=4) (i₂:=0) (n:=1) (g:=⟨2168,107,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(univar (cert.path.test bound))) (i₁:=3) (m:=4) (i₂:=0) (n:=1) (testFit.cert (i₁:=6) (m:=8) (i₂:=0) (n:=1) (g:=⟨2271,107,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(univar (cert.path.test bound))) (i₁:=7) (m:=8) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.test bound))) (i₁:=14) (m:=16) (i₂:=0) (n:=1) (testFit.cert (i₁:=28) (m:=32) (i₂:=0) (n:=1) (g:=⟨2477,107,1⟩) (by decide) (by decide) (by decide +kernel))
      (testFit.cert (i₁:=29) (m:=32) (i₂:=0) (n:=1) (g:=⟨2477,107,1⟩) (by decide) (by decide) (by decide +kernel)))
      (cutX (f:=(univar (cert.path.test bound))) (i₁:=15) (m:=16) (i₂:=0) (n:=1) (testFit.cert (i₁:=30) (m:=32) (i₂:=0) (n:=1) (g:=⟨2477,107,1⟩) (by decide) (by decide) (by decide +kernel))
      (testFit.cert (i₁:=31) (m:=32) (i₂:=0) (n:=1) (g:=⟨2477,107,1⟩) (by decide) (by decide) (by decide +kernel)))))))

lemma tail : bound.tail≤cert.path.low 1 := by norm_num [low,Rule.path,aLo,bound,cert,poly]
lemma pays : cert.path.Pays S level u₀ x₀ :=
  safe good spos (by norm_num [level]) unit.le safe_bound (fun _ hw => certify checks hw) tail

end PL01.Family.Coin.Noise.Stamp.C094
