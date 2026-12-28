import Papers.JuncoTail
import Papers.Enclose
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}
open PL01.Family.Bounds
variable {a b c d : ℤ}

/-- Exact arithmetic for the two series at a rational argument.
    The parameters are a/60 and b/60. -/
structure Digits where
  s : ℤ
  v : ℤ
  A : ℤ
  B : ℤ
  P : ℤ
  Q : ℤ

namespace Digits
def step (a b c : ℤ) (i : ℕ) (f : Digits) : Digits :=
  let k := (i:ℤ)+1
  let u := 60*(f.P+f.B)
  let v := a*f.A+b*f.Q
  ⟨c*u,c*v,c*(u+60*k*f.P),c*(v+b*k*f.Q),c*60*k*f.A,c*60*k*f.B⟩

structure Encodes (f : Digits) (u : Coeff) (r : ℝ) : Prop where
  s : (f.s:ℝ)=u.s*r
  v : (f.v:ℝ)=u.v*r
  A : (f.A:ℝ)=u.a*r
  B : (f.B:ℝ)=u.b*r
  P : (f.P:ℝ)=u.prevA*r
  Q : (f.Q:ℝ)=u.prevB*r

lemma step_ok (a b c : ℤ) (i : ℕ) {f : Digits} {u : Coeff} (h : f.Encodes u r) :
    (step a b c i f).Encodes (Coeff.update ((a:ℝ)/60) ((b:ℝ)/60) i u)
      (r*c*60*((i:ℝ)+1)) := by
  constructor <;>
    simp only [step,Coeff.update,Int.cast_add,Int.cast_ofNat,Int.cast_mul,Int.cast_one,
      Int.cast_natCast,h.P,h.Q,h.A,h.B] <;> field_simp
end Digits

def base (first : Bool) : Digits := if first then ⟨1,0,1,0,0,0⟩ else ⟨0,1,0,1,0,0⟩
def u (first : Bool) : ℝ := if first then 1 else 0
def v (first : Bool) : ℝ := if first then 0 else 1

structure Record where
  coeff : Digits
  l : ℤ
  r : ℤ
  den : ℤ

namespace Record
def fac (i : ℕ) : ℤ := 60*((i:ℤ)+1)*D
def update (a b c : ℤ) (i : ℕ) (w : Record) : Record :=
  ⟨w.coeff.step a b c i,(w.l+w.coeff.s)*fac i,(w.r+w.coeff.v)*fac i,w.den*fac i⟩

def run (a b c : ℤ) (first : Bool) : ℕ → Record
  | 0 => ⟨base first,0,0,1⟩
  | i+1 => update a b c i (run a b c first i)
end Record

end PL01.Family.PG.Transfer.Columns
