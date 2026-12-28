import Papers.SignPlots
/-! Four boxes, eight sign tests each. Evaluated entirely by kernel reduction. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
namespace Check
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def AnC : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := -Z
  C q y t u
lemma AnC_ok : AnC.OK radix := by decide +kernel

def AnJq : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := -Z
  J q y t u q
lemma AnJq_ok : AnJq.OK radix := by decide +kernel

def AnJr : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := -Z
  J q y t u 1
lemma AnJr_ok : AnJr.OK radix := by decide +kernel

def AnHq : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := -Z
  H q y t u q
lemma AnHq_ok : AnHq.OK radix := by decide +kernel

def AnHr : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := -Z
  H q y t u 1
lemma AnHr_ok : AnHr.OK radix := by decide +kernel

def Anedge : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := -Z
  edge q y t u
lemma Anedge_ok : Anedge.OK radix := by decide +kernel

def Antip : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := -Z
  tip q y t u
lemma Antip_ok : Antip.OK radix := by decide +kernel

def Anback : Plot :=
  let q : Plot := frac 7 8*X
  let y : Plot := -Z
  let k : Plot := 7*q
  let b : Plot := 5
  back q y k b
lemma Anback_ok : Anback.OK radix := by decide +kernel

def ApC : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := Z
  C q y t u
lemma ApC_ok : ApC.OK radix := by decide +kernel

def ApJq : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := Z
  J q y t u q
lemma ApJq_ok : ApJq.OK radix := by decide +kernel

def ApJr : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := Z
  J q y t u 1
lemma ApJr_ok : ApJr.OK radix := by decide +kernel

def ApHq : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := Z
  H q y t u q
lemma ApHq_ok : ApHq.OK radix := by decide +kernel

def ApHr : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := Z
  H q y t u 1
lemma ApHr_ok : ApHr.OK radix := by decide +kernel

def Apedge : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := Z
  edge q y t u
lemma Apedge_ok : Apedge.OK radix := by decide +kernel

def Aptip : Plot :=
  let q : Plot := frac 7 8*X
  let u : Plot := 1
  let t : Plot := 1-frac 1 4*Y
  let y : Plot := Z
  tip q y t u
lemma Aptip_ok : Aptip.OK radix := by decide +kernel

def Apback : Plot :=
  let q : Plot := frac 7 8*X
  let y : Plot := Z
  let k : Plot := 7*q
  let b : Plot := 3
  back q y k b
lemma Apback_ok : Apback.OK radix := by decide +kernel

def BnC : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := -Z
  C q y t u
lemma BnC_ok : BnC.OK radix := by decide +kernel

def BnJq : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := -Z
  J q y t u q
lemma BnJq_ok : BnJq.OK radix := by decide +kernel

def BnJr : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := -Z
  J q y t u 1
lemma BnJr_ok : BnJr.OK radix := by decide +kernel

def BnHq : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := -Z
  H q y t u q
lemma BnHq_ok : BnHq.OK radix := by decide +kernel

def BnHr : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := -Z
  H q y t u 1
lemma BnHr_ok : BnHr.OK radix := by decide +kernel

def Bnedge : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := -Z
  edge q y t u
lemma Bnedge_ok : Bnedge.OK radix := by decide +kernel

def Bntip : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := -Z
  tip q y t u
lemma Bntip_ok : Bntip.OK radix := by decide +kernel

def Bnback : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let y : Plot := -Z
  let k : Plot := 15*q-7
  let b : Plot := 5
  back q y k b
lemma Bnback_ok : Bnback.OK radix := by decide +kernel

def BpC : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := Z
  C q y t u
lemma BpC_ok : BpC.OK radix := by decide +kernel

def BpJq : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := Z
  J q y t u q
lemma BpJq_ok : BpJq.OK radix := by decide +kernel

def BpJr : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := Z
  J q y t u 1
lemma BpJr_ok : BpJr.OK radix := by decide +kernel

def BpHq : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := Z
  H q y t u q
lemma BpHq_ok : BpHq.OK radix := by decide +kernel

def BpHr : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := Z
  H q y t u 1
lemma BpHr_ok : BpHr.OK radix := by decide +kernel

def Bpedge : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := Z
  edge q y t u
lemma Bpedge_ok : Bpedge.OK radix := by decide +kernel

def Bptip : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let u : Plot := 4*q
  let t : Plot := 4*q-7*Y*(1-q)
  let y : Plot := Z
  tip q y t u
lemma Bptip_ok : Bptip.OK radix := by decide +kernel

def Bpback : Plot :=
  let q : Plot := frac 7 8+frac 1 8*X
  let y : Plot := Z
  let k : Plot := 15*q-7
  let b : Plot := 3
  back q y k b
lemma Bpback_ok : Bpback.OK radix := by decide +kernel
end Check
end PL01.Family.PG.Polys
