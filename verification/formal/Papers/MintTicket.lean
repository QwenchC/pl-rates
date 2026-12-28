import Papers.MintEdges
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

structure Ticket where
  z : ℤ
  r : ℤ
  m : ℤ
  s : ℤ
  h : ℤ
deriving DecidableEq

namespace Ticket
variable (t p : Ticket)
def add := Ticket.mk (t.z+p.z) (t.r+p.r) (t.m+p.m) (t.s+p.s) (t.h+p.h)
def mult (n : ℕ) := Ticket.mk (n*t.z) (n*t.r) (n*t.m) (n*t.s) (n*t.h)

def due (G : Market) := G.U*t.z/D-G.V*t.r/Q-
  (G.fee*t.m/D+G.σ*(t.s+a*t.h)/(2*(D:ℝ)^3))

lemma due_add (G : Market) : (t.add p).due G=t.due G+p.due G := by
  simp only [add,due,Int.cast_add]
  ring

lemma due_mult (G : Market) (n : ℕ) : (t.mult n).due G=n*t.due G := by
  simp only [mult,due,Int.cast_mul,Int.cast_natCast]
  ring

def edge (I J : Node) : Ticket :=
  ⟨(J.z:ℤ)-I.z,(J.r:ℤ)-I.r,0,0,0⟩

def gate (J : Node) (k : ℕ) : Ticket :=
  ⟨J.z,J.r,(D:ℤ)+J.z,(k:ℤ)^2*J.z-2*((D:ℤ)+J.z)*k*D+(k:ℤ)*J.v*D,(k:ℤ)^2*J.z⟩

lemma due_edge (G : Market) (I J : Node) :
    (edge I J).due G=amount G J-amount G I := by
  simp only [edge,due,Int.cast_sub,Int.cast_zero,Int.cast_natCast,amount,Node.cast_idx,Node.tax]
  ring

lemma due_gate (G : Market) (J : Node) (k : ℕ) :
    (gate J k).due G=amount G J-addOn G.fee G.σ J.idx ((k:ℝ)/D) J.test := by
  have hd := dp
  simp only [gate,due,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_ofNat,amount,Node.cast_idx,Node.tax,addOn,expense,β,Node.test]
  field_simp
  ring
end Ticket

end PL01.Family.Coin.Noise.Price
