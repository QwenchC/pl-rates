import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def LPlength : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  1-bias q ℓ u
lemma LPlength_ok : LPlength.OK pack := by decide +kernel

def LPomegal : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 12 25)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  omega q ℓ u y a d
lemma LPomegal_ok : LPomegal.OK pack := by decide +kernel

def LPomegar : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 12 25)+(frac 13 25)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  omega q ℓ u y a d
lemma LPomegar_ok : LPomegar.OK pack := by decide +kernel

def LPdisc : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  disc q ℓ (bias q ℓ u) y a 1
lemma LPdisc_ok : LPdisc.OK pack := by decide +kernel

def LPHA0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d q
lemma LPHA0_ok : LPHA0.OK pack := by decide +kernel

def LPEA0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkA q ℓ u y a d q)
lemma LPEA0_ok : LPEA0.OK pack := by decide +kernel

def LPHB0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkA q ℓ u y a d 1
lemma LPHB0_ok : LPHB0.OK pack := by decide +kernel

def LPEB0 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkA q ℓ u y a d 1)
lemma LPEB0_ok : LPEB0.OK pack := by decide +kernel

def LPHA1 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d q
lemma LPHA1_ok : LPHA1.OK pack := by decide +kernel

def LPEA1 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  short q ℓ y a (darkB q ℓ u y a d q)
lemma LPEA1_ok : LPEA1.OK pack := by decide +kernel

def LPHB1 : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -(Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  darkB q ℓ u y a d 1
lemma LPHB1_ok : LPHB1.OK pack := by decide +kernel

def LPEB1l : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 3 4)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkB q ℓ u y a d 1)
lemma LPEB1l_ok : LPEB1l.OK pack := by decide +kernel

def LPEB1r : Plot :=
  let ℓ : Plot := (frac 3 4)*Y
  let u : Plot := ℓ
  let q : Plot := (frac 2 5)+(quota ℓ u-(frac 2 5))*X
  let y : Plot := -((frac 3 4)+(frac 1 4)*Z)
  let h : Plot := (frac 7 8)
  let a : Plot := rear q y h
  let d : Plot := speed q y h
  long q ℓ y a (darkB q ℓ u y a d 1)
lemma LPEB1r_ok : LPEB1r.OK pack := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
