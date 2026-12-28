import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def S2LLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b q 0
lemma S2LLA_ok : S2LLA.OK ⟨276,12,15⟩ := by decide +kernel

def S2LRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b q 0
lemma S2LRA_ok : S2LRA.OK ⟨276,11,14⟩ := by decide +kernel

def S2RRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b q 0
lemma S2RRA_ok : S2RRA.OK ⟨276,10,13⟩ := by decide +kernel

def S2LLB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LL q l x a b ((frac 1 2)*(q+1)) 0-LL q l x a b 1 0-LL q l x a b q 0
lemma S2LLB_ok : S2LLB.OK ⟨276,12,15⟩ := by decide +kernel

def S2LRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LR q l x a b ((frac 1 2)*(q+1)) 0-LR q l x a b 1 0-LR q l x a b q 0
lemma S2LRB_ok : S2LRB.OK ⟨276,11,14⟩ := by decide +kernel

def S2RRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*RR q l x a b ((frac 1 2)*(q+1)) 0-RR q l x a b 1 0-RR q l x a b q 0
lemma S2RRB_ok : S2RRB.OK ⟨276,10,13⟩ := by decide +kernel

def S2LLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b 1 0
lemma S2LLC_ok : S2LLC.OK ⟨276,12,15⟩ := by decide +kernel

def S2LRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b 1 0
lemma S2LRC_ok : S2LRC.OK ⟨276,11,14⟩ := by decide +kernel

def S2RRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b 1 0
lemma S2RRC_ok : S2RRC.OK ⟨276,10,13⟩ := by decide +kernel

def S2num : Plot :=
  let x : Plot := Z
  let b : Plot := 1-x
  b
lemma S2num_ok : S2num.OK ⟨276,1,1⟩ := by decide +kernel

def S2init : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a0 : Plot := flat q (0) h
  let b0 : Plot := 1-(0)
  start q a0 b0
lemma S2init_ok : S2init.OK ⟨276,3,3⟩ := by decide +kernel

def S2odeL : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)*Z)
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S2odeL_ok : S2odeL.OK ⟨420,6,7⟩ := by decide +kernel

def S2odeR : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)+(frac 1 2)*Z)
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S2odeR_ok : S2odeR.OK ⟨424,6,7⟩ := by decide +kernel

def S2disc : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 1 16)+(frac 3 16)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := 1
  guard q l x h
lemma S2disc_ok : S2disc.OK ⟨276,4,5⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
