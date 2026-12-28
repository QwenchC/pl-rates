import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def PSLLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  LL q l x a b 1 0
lemma PSLLA_ok : PSLLA.OK ⟨258,12,13⟩ := by decide +kernel

def PSLRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  LR q l x a b 1 0
lemma PSLRA_ok : PSLRA.OK ⟨258,11,12⟩ := by decide +kernel

def PSRRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  RR q l x a b 1 0
lemma PSRRA_ok : PSRRA.OK ⟨258,10,11⟩ := by decide +kernel

def PStipA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  tip q l x a b 0
lemma PStipA_ok : PStipA.OK ⟨258,9,11⟩ := by decide +kernel

def PSodeA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let ax : Plot := slope q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  let bx : Plot := grad (cPS1 r y) (cPS2 r y) 0 x
  flow q l p x a ax b bx 0
lemma PSodeA_ok : PSodeA.OK ⟨342,15,16⟩ := by decide +kernel

def PSLLB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  4*LL q l x a b 1 ((frac 1 2)*limit q p)-LL q l x a b 1 (limit q p)-LL q l x a b 1 0
lemma PSLLB_ok : PSLLB.OK ⟨258,13,14⟩ := by decide +kernel

def PSLRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  4*LR q l x a b 1 ((frac 1 2)*limit q p)-LR q l x a b 1 (limit q p)-LR q l x a b 1 0
lemma PSLRB_ok : PSLRB.OK ⟨258,12,13⟩ := by decide +kernel

def PSRRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  4*RR q l x a b 1 ((frac 1 2)*limit q p)-RR q l x a b 1 (limit q p)-RR q l x a b 1 0
lemma PSRRB_ok : PSRRB.OK ⟨258,11,12⟩ := by decide +kernel

def PStipB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  4*tip q l x a b ((frac 1 2)*limit q p)-tip q l x a b (limit q p)-tip q l x a b 0
lemma PStipB_ok : PStipB.OK ⟨258,10,12⟩ := by decide +kernel

def PSodeB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let ax : Plot := slope q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  let bx : Plot := grad (cPS1 r y) (cPS2 r y) 0 x
  4*flow q l p x a ax b bx ((frac 1 2)*limit q p)-flow q l p x a ax b bx (limit q p)-flow q l p x a ax b bx 0
lemma PSodeB_ok : PSodeB.OK ⟨342,16,17⟩ := by decide +kernel

def PSLLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  LL q l x a b 1 (limit q p)
lemma PSLLC_ok : PSLLC.OK ⟨258,13,14⟩ := by decide +kernel

def PSLRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  LR q l x a b 1 (limit q p)
lemma PSLRC_ok : PSLRC.OK ⟨258,12,13⟩ := by decide +kernel

def PSRRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  RR q l x a b 1 (limit q p)
lemma PSRRC_ok : PSRRC.OK ⟨258,11,12⟩ := by decide +kernel

def PStipC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  tip q l x a b (limit q p)
lemma PStipC_ok : PStipC.OK ⟨258,10,12⟩ := by decide +kernel

def PSodeC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let ax : Plot := slope q x 4
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  let bx : Plot := grad (cPS1 r y) (cPS2 r y) 0 x
  flow q l p x a ax b bx (limit q p)
lemma PSodeC_ok : PSodeC.OK ⟨342,16,17⟩ := by decide +kernel

def PSnum : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let b : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 x
  b
lemma PSnum_ok : PSnum.OK ⟨258,3,2⟩ := by decide +kernel

def PSinit : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := (frac 3 4)*y
  let p : Plot := l
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a0 : Plot := roof q (0) 4
  let b0 : Plot := cub (cPS0 r y) (cPS1 r y) (cPS2 r y) 0 (0)
  start q a0 b0
lemma PSinit_ok : PSinit.OK ⟨258,4,3⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
