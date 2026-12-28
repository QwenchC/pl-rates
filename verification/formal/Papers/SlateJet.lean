import Papers.SlatePiece
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

/-- In kernel checks all four fields contain integers or a Boolean.
The p field is the value polynomial, and g stores the linear perturbations. -/
structure Jet where
  p : ℕ
  g : ℕ
  err : ℕ
  ok : Bool

namespace Grid
def seed (A : Grid) (p g e : ℕ) : Jet :=
  ⟨A.packed 1 p,A.packed A.n g,e,true⟩
def base (A : Grid) (p e : ℕ) : Jet := ⟨A.packed 1 p,A.empty A.n,e,true⟩
def num (A : Grid) (u : ℕ) : Jet :=
  A.base (A.empty 1+A.unit*u) 0
def valSize (A : Grid) (x : Jet) := A.magnitude 1 x.p
def linSize (A : Grid) (x : Jet) := A.magnitude A.n x.g
def total (A : Grid) (x : Jet) := A.valSize x+A.linSize x+x.err
def add (A : Grid) (x y : Jet) : Jet :=
  let p := A.plus 1 x.p y.p
  let g := A.plus A.n x.g y.g
  ⟨p.data,g.data,x.err+y.err,x.ok && y.ok && p.ok && g.ok⟩
def sub (A : Grid) (x y : Jet) : Jet :=
  let p := A.minus 1 x.p y.p
  let g := A.minus A.n x.g y.g
  ⟨p.data,g.data,x.err+y.err,x.ok && y.ok && p.ok && g.ok⟩

def cross (A : Grid) (x y : Jet) :=
  A.total x*y.err+(A.valSize y+A.linSize y)*x.err+A.linSize x*A.linSize y
def mul (A : Grid) (x y : Jet) : Jet :=
  let p := A.product x.p y.p
  let g := A.combine x.p y.p x.g y.g
  ⟨p.data,g.data,p.err+g.err+(A.cross x y/A.unit+1),x.ok && y.ok && p.ok && g.ok⟩
end Grid

end PL01.Family.TwoQuery.Slate
