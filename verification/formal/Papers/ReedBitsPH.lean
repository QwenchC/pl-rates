import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def PHLLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  LL q l x a b 1 0
lemma PHLLA_ok : PHLLA.OK ⟨258,12,13⟩ := by decide +kernel

def PHLRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  LR q l x a b 1 0
lemma PHLRA_ok : PHLRA.OK ⟨258,11,12⟩ := by decide +kernel

def PHRRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  RR q l x a b 1 0
lemma PHRRA_ok : PHRRA.OK ⟨258,10,11⟩ := by decide +kernel

def PHtipA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  tip q l x a b 0
lemma PHtipA_ok : PHtipA.OK ⟨258,9,11⟩ := by decide +kernel

def PHodeA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  let bx : Plot := grad (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  flow q l p x a ax b bx 0
lemma PHodeA_ok : PHodeA.OK ⟨342,15,16⟩ := by decide +kernel

def PHLLB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  4*LL q l x a b 1 ((frac 1 2)*limit q p)-LL q l x a b 1 (limit q p)-LL q l x a b 1 0
lemma PHLLB_ok : PHLLB.OK ⟨258,13,14⟩ := by decide +kernel

def PHLRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  4*LR q l x a b 1 ((frac 1 2)*limit q p)-LR q l x a b 1 (limit q p)-LR q l x a b 1 0
lemma PHLRB_ok : PHLRB.OK ⟨258,12,13⟩ := by decide +kernel

def PHRRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  4*RR q l x a b 1 ((frac 1 2)*limit q p)-RR q l x a b 1 (limit q p)-RR q l x a b 1 0
lemma PHRRB_ok : PHRRB.OK ⟨258,11,12⟩ := by decide +kernel

def PHtipB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  4*tip q l x a b ((frac 1 2)*limit q p)-tip q l x a b (limit q p)-tip q l x a b 0
lemma PHtipB_ok : PHtipB.OK ⟨258,10,12⟩ := by decide +kernel

def PHodeB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  let bx : Plot := grad (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  4*flow q l p x a ax b bx ((frac 1 2)*limit q p)-flow q l p x a ax b bx (limit q p)-flow q l p x a ax b bx 0
lemma PHodeB_ok : PHodeB.OK ⟨342,16,17⟩ := by decide +kernel

def PHLLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  LL q l x a b 1 (limit q p)
lemma PHLLC_ok : PHLLC.OK ⟨258,13,14⟩ := by decide +kernel

def PHLRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  LR q l x a b 1 (limit q p)
lemma PHLRC_ok : PHLRC.OK ⟨258,12,13⟩ := by decide +kernel

def PHRRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  RR q l x a b 1 (limit q p)
lemma PHRRC_ok : PHRRC.OK ⟨258,11,12⟩ := by decide +kernel

def PHtipCL : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)*Z)
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  tip q l x a b (limit q p)
lemma PHtipCL_ok : PHtipCL.OK ⟨318,10,12⟩ := by decide +kernel

def PHtipCR : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)+(frac 1 2)*Z)
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  tip q l x a b (limit q p)
lemma PHtipCR_ok : PHtipCR.OK ⟨322,10,12⟩ := by decide +kernel

def PHodeCLL : Plot :=
  let r : Plot := ((frac 1 3)*X)
  let y : Plot := Y
  let x : Plot := ((frac 1 2)*Z)
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  let bx : Plot := grad (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma PHodeCLL_ok : PHodeCLL.OK ⟨406,16,17⟩ := by decide +kernel

def PHodeCLRL : Plot :=
  let r : Plot := ((frac 1 3)*X)
  let y : Plot := ((frac 1 2)*Y)
  let x : Plot := ((frac 1 2)+(frac 1 2)*Z)
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  let bx : Plot := grad (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma PHodeCLRL_ok : PHodeCLRL.OK ⟨414,16,17⟩ := by decide +kernel

def PHodeCLRR : Plot :=
  let r : Plot := ((frac 1 3)*X)
  let y : Plot := ((frac 1 2)+(frac 1 2)*Y)
  let x : Plot := ((frac 1 2)+(frac 1 2)*Z)
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  let bx : Plot := grad (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma PHodeCLRR_ok : PHodeCLRR.OK ⟨418,16,17⟩ := by decide +kernel

def PHodeCRL : Plot :=
  let r : Plot := ((frac 1 3)+(frac 2 3)*X)
  let y : Plot := ((frac 1 3)*Y)
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  let bx : Plot := grad (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma PHodeCRL_ok : PHodeCRL.OK ⟨410,16,17⟩ := by decide +kernel

def PHodeCRR : Plot :=
  let r : Plot := ((frac 1 3)+(frac 2 3)*X)
  let y : Plot := ((frac 1 3)+(frac 2 3)*Y)
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  let bx : Plot := grad (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma PHodeCRR_ok : PHodeCRR.OK ⟨414,16,17⟩ := by decide +kernel

def PHnum : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let b : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) x
  b
lemma PHnum_ok : PHnum.OK ⟨258,3,2⟩ := by decide +kernel

def PHinit : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a0 : Plot := 32768
  let b0 : Plot := cub (cPH0 r y) (cPH1 r y) (cPH2 r y) (cPH3 r y) (0)
  start q a0 b0
lemma PHinit_ok : PHinit.OK ⟨258,4,3⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
