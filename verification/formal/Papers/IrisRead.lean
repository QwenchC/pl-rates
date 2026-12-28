import Papers.IrisLimit
import Papers.HazelDPath
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}
open Plane
namespace Delta.Data

def advance (Y : Data) (p : ℝ → ℝ) :=
  ∀ t∈Icc (0:ℝ) 1,Y.eta (Y.x+p t)<0 ∨
    0<Y.lin (Y.x+p t)-(Y.x+p t) ∧ Rise (fun r => Y.extra (Y.x+p r)) t

def localBound (Y : Data) (p : ℝ → ℝ) :=
  ∀ t∈Icc (0:ℝ) 1,Y.eta (Y.x+p t)<0 ∨
    0<Y.lin (Y.x+p t)-(Y.x+p t) ∧ 0<(1/36:ℝ)-p t*p t

lemma read_DR (H : lawDR.okay Y.vals) : Y.advance (fun t => 0-Y.x*t) := by
  obtain ⟨_,_,_,h⟩ := simple H rfl
  exact h
lemma read_DL (H : lawDL.okay Y.vals) : Y.advance (fun t => Y.bound*t) := by
  obtain ⟨_,_,_,h⟩ := simple H rfl
  exact h
lemma read_NR (H : lawNR.okay Y.vals) : Y.x<1/64 ∧ Y.advance (fun t => 0-(1/64)*t) := by
  obtain ⟨_,_,_,h⟩ := simple H rfl
  exact ⟨sub_pos.mp (h 0 (left_mem_Icc.mpr zero_le_one)).1,fun t ht => (h t ht).2⟩
lemma read_ER (H : lawER.okay Y.vals) : Y.localBound (fun t => 0-Y.x*t) := by
  obtain ⟨_,_,_,h⟩ := simple H rfl
  exact h
lemma read_EL (H : lawEL.okay Y.vals) : Y.localBound (fun t => Y.bound*t) := by
  obtain ⟨_,_,_,h⟩ := simple H rfl
  exact h
end Delta.Data

end PL01.Family.TwoQuery.Slate
