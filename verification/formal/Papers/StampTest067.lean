import Papers.StampGood067
import Papers.StampRate067
import Papers.StampPoles
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C067
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
def testP (A : Plot) :=
  (Plot.frac 4121320343559642573202533 250000000000000000000000)+(Plot.frac 23313708498984760390413509 1000000000000000000000000)*cert.V A^2-
    (cert.lower A-(Plot.frac 4060207060512871219497251 1000000000000000000000000)-(Plot.frac 902070897580706964984751 500000000000000000000000)*cert.V A)^2

lemma testFit : Fit (univar (cert.path.test bound)) (sheet testP) := by
  apply fit_one
  · unfold Curve.test; simp only [low,Rule.path];fun_prop
  intro X p
  simp only [testP,Plot.times,Plot.plus,Plot.minus,Plot.pow,
    cert.val_lower (by decide +kernel) (by decide +kernel),cert.val_V (by decide +kernel),
    Plot.fraction 4060207060512871219497251 _ (by decide : 1000000000000000000000000≠0),
    Plot.fraction 902070897580706964984751 _ (by decide : 500000000000000000000000≠0),
    Plot.fraction 4121320343559642573202533 _ (by decide : 250000000000000000000000≠0),
    Plot.fraction 23313708498984760390413509 _ (by decide : 1000000000000000000000000≠0),Nat.cast_ofNat,test,bound]

lemma checks : Box (univar (cert.path.test bound)) 0 1 0 1 :=
  (cutX (f:=(univar (cert.path.test bound))) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutX (f:=(univar (cert.path.test bound))) (i₁:=0) (m:=2) (i₂:=0) (n:=1) (testFit.cert (i₁:=0) (m:=4) (i₂:=0) (n:=1) (g:=⟨2048,87,1⟩) (by decide) (by decide) (by decide +kernel))
      (cutX (f:=(univar (cert.path.test bound))) (i₁:=1) (m:=4) (i₂:=0) (n:=1) (testFit.cert (i₁:=2) (m:=8) (i₂:=0) (n:=1) (g:=⟨2131,87,1⟩) (by decide) (by decide) (by decide +kernel))
      (testFit.cert (i₁:=3) (m:=8) (i₂:=0) (n:=1) (g:=⟨2131,87,1⟩) (by decide) (by decide) (by decide +kernel))))
      (testFit.cert (i₁:=1) (m:=2) (i₂:=0) (n:=1) (g:=⟨1965,87,1⟩) (by decide) (by decide) (by decide +kernel)))

lemma tail : bound.tail≤cert.path.low 1 := by norm_num [low,Rule.path,aLo,bound,cert,poly]
lemma pays : cert.path.Pays 1 1 ulim xlim := by
  have e : ulim^2+xlim^2≤1 := by
    rw [ulim,sq_sqrt (by norm_num [xlim])]
    linarith
  exact safe good zero_lt_one zero_le_one e safe_bound.1 (fun _ hw => certify checks hw) tail

end PL01.Family.Coin.Noise.Stamp.C067
