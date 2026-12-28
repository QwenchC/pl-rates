import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def LMlength : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  1-bias q ℓ u
lemma LMlength_ok : LMlength.OK pack := by decide +kernel

def LMomegal : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 12 25)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  omega q ℓ u y a d
lemma LMomegal_ok : LMomegal.OK pack := by decide +kernel

def LMomegar : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 12 25)+(frac 13 25)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  omega q ℓ u y a d
lemma LMomegar_ok : LMomegar.OK pack := by decide +kernel

def LMdisc : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  disc q ℓ (bias q ℓ u) y a 1
lemma LMdisc_ok : LMdisc.OK pack := by decide +kernel

def LMHA0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d q
lemma LMHA0_ok : LMHA0.OK pack := by decide +kernel

def LMEA0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkA q ℓ u y a d q)
lemma LMEA0_ok : LMEA0.OK pack := by decide +kernel

def LMHB0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d 1
lemma LMHB0_ok : LMHB0.OK pack := by decide +kernel

def LMEB0 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkA q ℓ u y a d 1)
lemma LMEB0_ok : LMEB0.OK pack := by decide +kernel

def LMHA1 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d q
lemma LMHA1_ok : LMHA1.OK pack := by decide +kernel

def LMEA1 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkB q ℓ u y a d q)
lemma LMEA1_ok : LMEA1.OK pack := by decide +kernel

def LMHB1 : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d 1
lemma LMHB1_ok : LMHB1.OK pack := by decide +kernel

def LMEB1l : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 3 4)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkB q ℓ u y a d 1)
lemma LMEB1l_ok : LMEB1l.OK pack := by decide +kernel

def LMEB1r : Plot :=
  let ℓ : Plot := -Y
  let u : Plot := 0
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 3 4)+(frac 1 4)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkB q ℓ u y a d 1)
lemma LMEB1r_ok : LMEB1r.OK pack := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
