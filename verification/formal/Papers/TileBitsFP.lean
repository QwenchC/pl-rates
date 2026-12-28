import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def FPlength : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u*X
  1-bias q ℓ u
lemma FPlength_ok : FPlength.OK pack := by decide +kernel

def FPomega : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u*X
  let y : Plot := Z
  let a : Plot := front q y
  let d : Plot := (frac 1 2)*q
  omega q ℓ u y a d-(frac 1 1000)
lemma FPomega_ok : FPomega.OK pack := by decide +kernel

def FPdisc : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u*X
  let y : Plot := Z
  let a : Plot := front q y
  disc q ℓ (bias q ℓ u) y a ((frac 3 5))
lemma FPdisc_ok : FPdisc.OK pack := by decide +kernel

def FPHA0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u*X
  let y : Plot := Z
  let a : Plot := front q y
  bright q ℓ u y a q
lemma FPHA0_ok : FPHA0.OK pack := by decide +kernel

def FPEA0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u*X
  let y : Plot := Z
  let a : Plot := front q y
  short q ℓ y a (bright q ℓ u y a q)
lemma FPEA0_ok : FPEA0.OK pack := by decide +kernel

def FPHB0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u*X
  let y : Plot := Z
  let a : Plot := front q y
  bright q ℓ u y a 1
lemma FPHB0_ok : FPHB0.OK pack := by decide +kernel

def FPEB0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := quota ℓ u*X
  let y : Plot := Z
  let a : Plot := front q y
  long q ℓ y a (bright q ℓ u y a 1)
lemma FPEB0_ok : FPEB0.OK pack := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
