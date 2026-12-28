import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def S0LLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b q 0
lemma S0LLA_ok : S0LLA.OK ⟨204,12,15⟩ := by decide +kernel

def S0LRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b q 0
lemma S0LRA_ok : S0LRA.OK ⟨204,11,14⟩ := by decide +kernel

def S0RRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b q 0
lemma S0RRA_ok : S0RRA.OK ⟨204,10,13⟩ := by decide +kernel

def S0LLB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LL q l x a b ((frac 1 2)*(q+1)) 0-LL q l x a b 1 0-LL q l x a b q 0
lemma S0LLB_ok : S0LLB.OK ⟨204,12,15⟩ := by decide +kernel

def S0LRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*LR q l x a b ((frac 1 2)*(q+1)) 0-LR q l x a b 1 0-LR q l x a b q 0
lemma S0LRB_ok : S0LRB.OK ⟨204,11,14⟩ := by decide +kernel

def S0RRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  4*RR q l x a b ((frac 1 2)*(q+1)) 0-RR q l x a b 1 0-RR q l x a b q 0
lemma S0RRB_ok : S0RRB.OK ⟨204,10,13⟩ := by decide +kernel

def S0LLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LL q l x a b 1 0
lemma S0LLC_ok : S0LLC.OK ⟨204,12,15⟩ := by decide +kernel

def S0LRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  LR q l x a b 1 0
lemma S0LRC_ok : S0LRC.OK ⟨204,11,14⟩ := by decide +kernel

def S0RRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let b : Plot := 1-x
  RR q l x a b 1 0
lemma S0RRC_ok : S0RRC.OK ⟨204,10,13⟩ := by decide +kernel

def S0num : Plot :=
  let x : Plot := Z
  let b : Plot := 1-x
  b
lemma S0num_ok : S0num.OK ⟨204,1,1⟩ := by decide +kernel

def S0init : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a0 : Plot := flat q (0) h
  let b0 : Plot := 1-(0)
  start q a0 b0
lemma S0init_ok : S0init.OK ⟨204,3,3⟩ := by decide +kernel

def S0odeLL : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 12 25)*((frac 2 3)*Z))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeLL_ok : S0odeLL.OK ⟨358,6,6⟩ := by decide +kernel

def S0odeLRL : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 3 4)*Y)
  let x : Plot := ((frac 12 25)*((frac 2 3)+(frac 1 3)*Z))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeLRL_ok : S0odeLRL.OK ⟨368,6,6⟩ := by decide +kernel

def S0odeLRRL : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 3 4)+(frac 1 4)*((frac 3 4)*Y))
  let x : Plot := ((frac 12 25)*((frac 2 3)+(frac 1 3)*Z))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeLRRL_ok : S0odeLRRL.OK ⟨380,6,6⟩ := by decide +kernel

def S0odeLRRRL : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 3 4)+(frac 1 4)*((frac 3 4)+(frac 1 4)*Y))
  let x : Plot := ((frac 12 25)*((frac 2 3)+(frac 1 3)*((frac 1 2)*Z)))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeLRRRL_ok : S0odeLRRRL.OK ⟨390,6,6⟩ := by decide +kernel

def S0odeLRRRR : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 3 4)+(frac 1 4)*((frac 3 4)+(frac 1 4)*Y))
  let x : Plot := ((frac 12 25)*((frac 2 3)+(frac 1 3)*((frac 1 2)+(frac 1 2)*Z)))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeLRRRR_ok : S0odeLRRRR.OK ⟨394,6,6⟩ := by decide +kernel

def S0odeRL : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 1 2)*Y)
  let x : Plot := ((frac 12 25)+(frac 13 25)*Z)
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeRL_ok : S0odeRL.OK ⟨368,6,6⟩ := by decide +kernel

def S0odeRRLL : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 1 2)+(frac 1 2)*((frac 1 2)*Y))
  let x : Plot := ((frac 12 25)+(frac 13 25)*((frac 1 2)*Z))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeRRLL_ok : S0odeRRLL.OK ⟨380,6,6⟩ := by decide +kernel

def S0odeRRLRL : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 1 2)+(frac 1 2)*((frac 1 2)+(frac 1 2)*Y))
  let x : Plot := ((frac 12 25)+(frac 13 25)*((frac 1 2)*((frac 1 2)*Z)))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeRRLRL_ok : S0odeRRLRL.OK ⟨388,6,6⟩ := by decide +kernel

def S0odeRRLRR : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 1 2)+(frac 1 2)*((frac 1 2)+(frac 1 2)*Y))
  let x : Plot := ((frac 12 25)+(frac 13 25)*((frac 1 2)*((frac 1 2)+(frac 1 2)*Z)))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeRRLRR_ok : S0odeRRLRR.OK ⟨392,6,6⟩ := by decide +kernel

def S0odeRRR : Plot :=
  let r : Plot := X
  let y : Plot := ((frac 1 2)+(frac 1 2)*Y)
  let x : Plot := ((frac 12 25)+(frac 13 25)*((frac 1 2)+(frac 1 2)*Z))
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  let a : Plot := flat q x h
  let ax : Plot := df q x h
  let b : Plot := 1-x
  let bx : Plot := -1
  energy q l p x a ax b bx
lemma S0odeRRR_ok : S0odeRRR.OK ⟨380,6,6⟩ := by decide +kernel

def S0disc : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*r
  let h : Plot := (frac 3 2)
  guard q l x h
lemma S0disc_ok : S0disc.OK ⟨204,4,5⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
