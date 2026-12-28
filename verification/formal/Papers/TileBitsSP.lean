import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def SPlength : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  1-bias q ℓ u
lemma SPlength_ok : SPlength.OK pack := by decide +kernel

def SPomega : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  omega q ℓ u y a d
lemma SPomega_ok : SPomega.OK pack := by decide +kernel

def SPdisc : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  disc q ℓ (bias q ℓ u) y a 1
lemma SPdisc_ok : SPdisc.OK pack := by decide +kernel

def SPHA0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d q
lemma SPHA0_ok : SPHA0.OK pack := by decide +kernel

def SPEA0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkA q ℓ u y a d q)
lemma SPEA0_ok : SPEA0.OK pack := by decide +kernel

def SPHB0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d 1
lemma SPHB0_ok : SPHB0.OK pack := by decide +kernel

def SPEB0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkA q ℓ u y a d 1)
lemma SPEB0_ok : SPEB0.OK pack := by decide +kernel

def SPHA1 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d q
lemma SPHA1_ok : SPHA1.OK pack := by decide +kernel

def SPEA1 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkB q ℓ u y a d q)
lemma SPEA1_ok : SPEA1.OK pack := by decide +kernel

def SPHB1 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d 1
lemma SPHB1_ok : SPHB1.OK pack := by decide +kernel

def SPEB1 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkB q ℓ u y a d 1)
lemma SPEB1_ok : SPEB1.OK pack := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
