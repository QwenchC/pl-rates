import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def NSLLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  LL q l x a b 1 0
lemma NSLLA_ok : NSLLA.OK ⟨244,12,13⟩ := by decide +kernel

def NSLRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  LR q l x a b 1 0
lemma NSLRA_ok : NSLRA.OK ⟨244,11,12⟩ := by decide +kernel

def NSRRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  RR q l x a b 1 0
lemma NSRRA_ok : NSRRA.OK ⟨244,10,11⟩ := by decide +kernel

def NStipA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  tip q l x a b 0
lemma NStipA_ok : NStipA.OK ⟨244,9,11⟩ := by decide +kernel

def NSodeA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let ax : Plot := slope q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  let bx : Plot := grad (cNS1 r y) (cNS2 r y) 0 x
  flow q l p x a ax b bx 0
lemma NSodeA_ok : NSodeA.OK ⟨328,15,16⟩ := by decide +kernel

def NSLLBL : Plot :=
  let r : Plot := ((frac 1 2)*X)
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  4*LL q l x a b 1 ((frac 1 2)*limit q p)-LL q l x a b 1 (limit q p)-LL q l x a b 1 0
lemma NSLLBL_ok : NSLLBL.OK ⟨304,13,13⟩ := by decide +kernel

def NSLLBR : Plot :=
  let r : Plot := ((frac 1 2)+(frac 1 2)*X)
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  4*LL q l x a b 1 ((frac 1 2)*limit q p)-LL q l x a b 1 (limit q p)-LL q l x a b 1 0
lemma NSLLBR_ok : NSLLBR.OK ⟨308,13,13⟩ := by decide +kernel

def NSLRBL : Plot :=
  let r : Plot := ((frac 1 2)*X)
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  4*LR q l x a b 1 ((frac 1 2)*limit q p)-LR q l x a b 1 (limit q p)-LR q l x a b 1 0
lemma NSLRBL_ok : NSLRBL.OK ⟨304,12,12⟩ := by decide +kernel

def NSLRBR : Plot :=
  let r : Plot := ((frac 1 2)+(frac 1 2)*X)
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  4*LR q l x a b 1 ((frac 1 2)*limit q p)-LR q l x a b 1 (limit q p)-LR q l x a b 1 0
lemma NSLRBR_ok : NSLRBR.OK ⟨308,12,12⟩ := by decide +kernel

def NSRRBL : Plot :=
  let r : Plot := ((frac 1 2)*X)
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  4*RR q l x a b 1 ((frac 1 2)*limit q p)-RR q l x a b 1 (limit q p)-RR q l x a b 1 0
lemma NSRRBL_ok : NSRRBL.OK ⟨304,11,11⟩ := by decide +kernel

def NSRRBR : Plot :=
  let r : Plot := ((frac 1 2)+(frac 1 2)*X)
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  4*RR q l x a b 1 ((frac 1 2)*limit q p)-RR q l x a b 1 (limit q p)-RR q l x a b 1 0
lemma NSRRBR_ok : NSRRBR.OK ⟨308,11,11⟩ := by decide +kernel

def NStipB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  4*tip q l x a b ((frac 1 2)*limit q p)-tip q l x a b (limit q p)-tip q l x a b 0
lemma NStipB_ok : NStipB.OK ⟨244,10,11⟩ := by decide +kernel

def NSodeB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let ax : Plot := slope q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  let bx : Plot := grad (cNS1 r y) (cNS2 r y) 0 x
  4*flow q l p x a ax b bx ((frac 1 2)*limit q p)-flow q l p x a ax b bx (limit q p)-flow q l p x a ax b bx 0
lemma NSodeB_ok : NSodeB.OK ⟨328,16,16⟩ := by decide +kernel

def NSLLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  LL q l x a b 1 (limit q p)
lemma NSLLC_ok : NSLLC.OK ⟨244,13,13⟩ := by decide +kernel

def NSLRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  LR q l x a b 1 (limit q p)
lemma NSLRC_ok : NSLRC.OK ⟨244,12,12⟩ := by decide +kernel

def NSRRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  RR q l x a b 1 (limit q p)
lemma NSRRC_ok : NSRRC.OK ⟨244,11,11⟩ := by decide +kernel

def NStipC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  tip q l x a b (limit q p)
lemma NStipC_ok : NStipC.OK ⟨244,10,11⟩ := by decide +kernel

def NSodeC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a : Plot := roof q x 4
  let ax : Plot := slope q x 4
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  let bx : Plot := grad (cNS1 r y) (cNS2 r y) 0 x
  flow q l p x a ax b bx (limit q p)
lemma NSodeC_ok : NSodeC.OK ⟨328,16,16⟩ := by decide +kernel

def NSnum : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let b : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 x
  b
lemma NSnum_ok : NSnum.OK ⟨244,3,2⟩ := by decide +kernel

def NSinit : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)*r)
  let a0 : Plot := roof q (0) 4
  let b0 : Plot := cub (cNS0 r y) (cNS1 r y) (cNS2 r y) 0 (0)
  start q a0 b0
lemma NSinit_ok : NSinit.OK ⟨244,4,3⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
