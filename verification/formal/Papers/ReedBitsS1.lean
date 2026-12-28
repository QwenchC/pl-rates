import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def S1LLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b q 0
lemma S1LLA_ok : S1LLA.OK ⟨276,12,15⟩ := by decide +kernel

def S1LRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b q 0
lemma S1LRA_ok : S1LRA.OK ⟨276,11,14⟩ := by decide +kernel

def S1RRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b q 0
lemma S1RRA_ok : S1RRA.OK ⟨276,10,13⟩ := by decide +kernel

def S1LLB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LL q l x a b ((frac 1 2)*(q+1)) 0-LL q l x a b 1 0-LL q l x a b q 0
lemma S1LLB_ok : S1LLB.OK ⟨276,12,15⟩ := by decide +kernel

def S1LRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LR q l x a b ((frac 1 2)*(q+1)) 0-LR q l x a b 1 0-LR q l x a b q 0
lemma S1LRB_ok : S1LRB.OK ⟨276,11,14⟩ := by decide +kernel

def S1RRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*RR q l x a b ((frac 1 2)*(q+1)) 0-RR q l x a b 1 0-RR q l x a b q 0
lemma S1RRB_ok : S1RRB.OK ⟨276,10,13⟩ := by decide +kernel

def S1LLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b 1 0
lemma S1LLC_ok : S1LLC.OK ⟨276,12,15⟩ := by decide +kernel

def S1LRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b 1 0
lemma S1LRC_ok : S1LRC.OK ⟨276,11,14⟩ := by decide +kernel

def S1RRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b 1 0
lemma S1RRC_ok : S1RRC.OK ⟨276,10,13⟩ := by decide +kernel

def S1num : Plot :=
  let x : Plot := Z
  let b : Plot := 1-x
  b
lemma S1num_ok : S1num.OK ⟨276,1,1⟩ := by decide +kernel

def S1init : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a0 : Plot := flat q (0) h
  let b0 : Plot := 1-(0)
  start q a0 b0
lemma S1init_ok : S1init.OK ⟨276,3,3⟩ := by decide +kernel

def S1odeL : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 12 25)*Z)
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S1odeL_ok : S1odeL.OK ⟨426,6,7⟩ := by decide +kernel

def S1odeRL : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 12 25)+(frac 13 25)*((frac 1 3)*Z))
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S1odeRL_ok : S1odeRL.OK ⟨440,6,7⟩ := by decide +kernel

def S1odeRR : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 12 25)+(frac 13 25)*((frac 1 3)+(frac 2 3)*Z))
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S1odeRR_ok : S1odeRR.OK ⟨444,6,7⟩ := by decide +kernel

def S1disc : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  guard q l x h
lemma S1disc_ok : S1disc.OK ⟨276,4,5⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
