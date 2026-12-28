import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
namespace Calc
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def NHLLA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  LL q l x a b 1 0
lemma NHLLA_ok : NHLLA.OK ⟨244,12,13⟩ := by decide +kernel

def NHLRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  LR q l x a b 1 0
lemma NHLRA_ok : NHLRA.OK ⟨244,11,12⟩ := by decide +kernel

def NHRRA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  RR q l x a b 1 0
lemma NHRRA_ok : NHRRA.OK ⟨244,10,11⟩ := by decide +kernel

def NHtipA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  tip q l x a b 0
lemma NHtipA_ok : NHtipA.OK ⟨244,9,11⟩ := by decide +kernel

def NHodeA : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  let bx : Plot := grad (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  flow q l p x a ax b bx 0
lemma NHodeA_ok : NHodeA.OK ⟨328,15,16⟩ := by decide +kernel

def NHLLB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  4*LL q l x a b 1 ((frac 1 2)*limit q p)-LL q l x a b 1 (limit q p)-LL q l x a b 1 0
lemma NHLLB_ok : NHLLB.OK ⟨244,13,13⟩ := by decide +kernel

def NHLRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  4*LR q l x a b 1 ((frac 1 2)*limit q p)-LR q l x a b 1 (limit q p)-LR q l x a b 1 0
lemma NHLRB_ok : NHLRB.OK ⟨244,12,12⟩ := by decide +kernel

def NHRRB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  4*RR q l x a b 1 ((frac 1 2)*limit q p)-RR q l x a b 1 (limit q p)-RR q l x a b 1 0
lemma NHRRB_ok : NHRRB.OK ⟨244,11,11⟩ := by decide +kernel

def NHtipB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  4*tip q l x a b ((frac 1 2)*limit q p)-tip q l x a b (limit q p)-tip q l x a b 0
lemma NHtipB_ok : NHtipB.OK ⟨244,10,11⟩ := by decide +kernel

def NHodeB : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  let bx : Plot := grad (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  4*flow q l p x a ax b bx ((frac 1 2)*limit q p)-flow q l p x a ax b bx (limit q p)-flow q l p x a ax b bx 0
lemma NHodeB_ok : NHodeB.OK ⟨328,16,16⟩ := by decide +kernel

def NHLLC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  LL q l x a b 1 (limit q p)
lemma NHLLC_ok : NHLLC.OK ⟨244,13,13⟩ := by decide +kernel

def NHLRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  LR q l x a b 1 (limit q p)
lemma NHLRC_ok : NHLRC.OK ⟨244,12,12⟩ := by decide +kernel

def NHRRC : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  RR q l x a b 1 (limit q p)
lemma NHRRC_ok : NHRRC.OK ⟨244,11,11⟩ := by decide +kernel

def NHtipCL : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)*Z)
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  tip q l x a b (limit q p)
lemma NHtipCL_ok : NHtipCL.OK ⟨304,10,11⟩ := by decide +kernel

def NHtipCR : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := ((frac 1 2)+(frac 1 2)*Z)
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  tip q l x a b (limit q p)
lemma NHtipCR_ok : NHtipCR.OK ⟨308,10,11⟩ := by decide +kernel

def NHodeCLLL : Plot :=
  let r : Plot := ((frac 3 4)*((frac 1 2)*X))
  let y : Plot := ((frac 5 8)*Y)
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  let bx : Plot := grad (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma NHodeCLLL_ok : NHodeCLLL.OK ⟨402,16,16⟩ := by decide +kernel

def NHodeCLLR : Plot :=
  let r : Plot := ((frac 3 4)*((frac 1 2)+(frac 1 2)*X))
  let y : Plot := ((frac 5 8)*Y)
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  let bx : Plot := grad (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma NHodeCLLR_ok : NHodeCLLR.OK ⟨406,16,16⟩ := by decide +kernel

def NHodeCLR : Plot :=
  let r : Plot := ((frac 3 4)*X)
  let y : Plot := ((frac 5 8)+(frac 3 8)*Y)
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  let bx : Plot := grad (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma NHodeCLR_ok : NHodeCLR.OK ⟨406,16,16⟩ := by decide +kernel

def NHodeCR : Plot :=
  let r : Plot := ((frac 3 4)+(frac 1 4)*X)
  let y : Plot := Y
  let x : Plot := Z
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a : Plot := 32768
  let ax : Plot := 0
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  let bx : Plot := grad (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  flow q l p x a ax b bx (limit q p)
lemma NHodeCR_ok : NHodeCR.OK ⟨396,16,16⟩ := by decide +kernel

def NHnum : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let x : Plot := Z
  let b : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) x
  b
lemma NHnum_ok : NHnum.OK ⟨244,3,2⟩ := by decide +kernel

def NHinit : Plot :=
  let r : Plot := X
  let y : Plot := Y
  let l : Plot := y-1
  let p : Plot := 0
  let q : Plot := Tile.Calc.quota l p*((frac 2 5)+(frac 3 5)*r)
  let a0 : Plot := 32768
  let b0 : Plot := cub (cNH0 r y) (cNH1 r y) (cNH2 r y) (cNH3 r y) (0)
  start q a0 b0
lemma NHinit_ok : NHinit.OK ⟨244,4,3⟩ := by decide +kernel
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
