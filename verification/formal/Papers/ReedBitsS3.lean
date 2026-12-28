import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def S3LLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b q 0
lemma S3LLA_ok : S3LLA.OK ⟨276,12,15⟩ := by decide +kernel

def S3LRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b q 0
lemma S3LRA_ok : S3LRA.OK ⟨276,11,14⟩ := by decide +kernel

def S3RRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b q 0
lemma S3RRA_ok : S3RRA.OK ⟨276,10,13⟩ := by decide +kernel

def S3LLB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LL q l x a b ((frac 1 2)*(q+1)) 0-LL q l x a b 1 0-LL q l x a b q 0
lemma S3LLB_ok : S3LLB.OK ⟨276,12,15⟩ := by decide +kernel

def S3LRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LR q l x a b ((frac 1 2)*(q+1)) 0-LR q l x a b 1 0-LR q l x a b q 0
lemma S3LRB_ok : S3LRB.OK ⟨276,11,14⟩ := by decide +kernel

def S3RRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*RR q l x a b ((frac 1 2)*(q+1)) 0-RR q l x a b 1 0-RR q l x a b q 0
lemma S3RRB_ok : S3RRB.OK ⟨276,10,13⟩ := by decide +kernel

def S3LLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b 1 0
lemma S3LLC_ok : S3LLC.OK ⟨276,12,15⟩ := by decide +kernel

def S3LRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b 1 0
lemma S3LRC_ok : S3LRC.OK ⟨276,11,14⟩ := by decide +kernel

def S3RRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b 1 0
lemma S3RRC_ok : S3RRC.OK ⟨276,10,13⟩ := by decide +kernel

def S3num : Plot :=
  let x : Plot := Z
  let b : Plot := 1-x
  b
lemma S3num_ok : S3num.OK ⟨276,1,1⟩ := by decide +kernel

def S3init : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a0 : Plot := flat q (0) h
  let b0 : Plot := 1-(0)
  start q a0 b0
lemma S3init_ok : S3init.OK ⟨276,3,3⟩ := by decide +kernel

def S3odeL : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)*Z)
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S3odeL_ok : S3odeL.OK ⟨420,6,7⟩ := by decide +kernel

def S3odeR : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)+(frac 1 2)*Z)
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S3odeR_ok : S3odeR.OK ⟨424,6,7⟩ := by decide +kernel

def S3disc : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 4)+(frac 1 2)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 1 2)
  guard q l x h
lemma S3disc_ok : S3disc.OK ⟨276,4,5⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
