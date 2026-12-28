import Papers.MintLedger
import Papers.MintTicket
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

structure Book where
  guards : Bool
  rows : Ledger
  price : Ticket

namespace Book
variable (A B : Book)
def joined : Book :=
  ⟨A.guards && B.guards,A.rows.merge B.rows,A.price.add B.price⟩

def transfer (i j n : ℕ) (I J : Node) : Book :=
  ⟨decide (I.check ∧ J.check),
    (Ledger.place I ((out I J).mult n) i 10).merge (Ledger.place J ((into I.z I.v J).mult n) j 10),
    (Ticket.edge I J).mult n⟩

def start (j n k : ℕ) (J : Node) : Book :=
  ⟨decide (J.check ∧ 2*k≤D),Ledger.place J ((into 0 k J).mult n) j 10,(Ticket.gate J k).mult n⟩

def Valid := A.guards=true → ∀ G : Market,A.rows.total G+A.price.due G≤0

lemma valid_join (ha : A.Valid) (hb : B.Valid) : (A.joined B).Valid := by
  intro h G
  simp only [joined,Bool.and_eq_true] at h
  rw [joined,Ledger.sum_merge,Ticket.due_add]
  linarith only [ha h.1 G,hb h.2 G]

lemma valid_transfer (i j n : ℕ) (I J : Node) : (transfer i j n I J).Valid := by
  intro h G
  simp only [transfer,decide_eq_true_eq] at h
  rw [transfer,Ledger.sum_merge,Ledger.value_place,Ledger.value_place,
    Ticket.due_mult,Ticket.due_edge,Qty.total,Qty.total,Qty.charge_mult,Qty.charge_mult]
  have he := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) (join_bound G h.1 h.2)
  simp only [Qty.mult,out,into,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast] at *
  linarith only [he]

lemma valid_start (j n k : ℕ) (J : Node) : (start j n k J).Valid := by
  intro h G
  simp only [start,decide_eq_true_eq] at h
  rw [start,Ledger.value_place,Ticket.due_mult,Ticket.due_gate,Qty.total,Qty.charge_mult]
  have he := mul_le_mul_of_nonneg_left (cap_edge G h.1 h.2) (Nat.cast_nonneg (α:=ℝ) n)
  simp only [Qty.mult,into,Int.cast_mul,Int.cast_one,Int.cast_natCast] at *
  linarith only [he]

def test (t : Ticket) := A.guards=true ∧ A.rows.check=true ∧ A.price=t
instance (t : Ticket) : Decidable (A.test t) := by unfold test;infer_instance

lemma pay {t : Ticket} (ha : A.Valid) (ht : A.test t) (G : Market) : t.due G≤0 := by
  rw [←ht.2.2]
  linarith only [ha ht.1 G,Ledger.nonneg G A.rows ht.2.1]
end Book

inductive Script
  | jump (i j n : ℕ) (I J : Node)
  | base (j n k : ℕ) (J : Node)
  | join (a b : Script)
namespace Script
def run : Script → Book
  | jump i j n I J => Book.transfer i j n I J
  | base j n k J => Book.start j n k J
  | join a b => (run a).joined (run b)

lemma valid (s : Script) : s.run.Valid := by
  induction s with
  | jump i j n I J => exact Book.valid_transfer i j n I J
  | base j n k J => exact Book.valid_start j n k J
  | join a b ha hb => exact Book.valid_join _ _ ha hb
end Script

end PL01.Family.Coin.Noise.Price
