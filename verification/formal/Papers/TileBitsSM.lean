import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def SMlength : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  1-bias q ℓ u
lemma SMlength_ok : SMlength.OK pack := by decide +kernel

def SMomegal : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -((frac 1 2)*Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  omega q ℓ u y a d
lemma SMomegal_ok : SMomegal.OK pack := by decide +kernel

def SMomegar : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -((frac 1 2)+(frac 1 2)*Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  omega q ℓ u y a d
lemma SMomegar_ok : SMomegar.OK pack := by decide +kernel

def SMdisc : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  disc q ℓ (bias q ℓ u) y a 1
lemma SMdisc_ok : SMdisc.OK pack := by decide +kernel

def SMHA0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d q
lemma SMHA0_ok : SMHA0.OK pack := by decide +kernel

def SMEA0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkA q ℓ u y a d q)
lemma SMEA0_ok : SMEA0.OK pack := by decide +kernel

def SMHB0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d 1
lemma SMHB0_ok : SMHB0.OK pack := by decide +kernel

def SMEB0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkA q ℓ u y a d 1)
lemma SMEB0_ok : SMEB0.OK pack := by decide +kernel

def SMHA1 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d q
lemma SMHA1_ok : SMHA1.OK pack := by decide +kernel

def SMEA1 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkB q ℓ u y a d q)
lemma SMEA1_ok : SMEA1.OK pack := by decide +kernel

def SMHB1 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d 1
lemma SMHB1_ok : SMHB1.OK pack := by decide +kernel

def SMEB1 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)*X
  let y : Plot := -(Z)
  let h : Plot := (frac 1 3)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkB q ℓ u y a d 1)
lemma SMEB1_ok : SMEB1.OK pack := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
