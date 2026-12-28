import Papers.LaurelDisplacement
import Papers.LaurelTail
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}

def localLoss (h : ℕ → ℝ) (i : Ix N) := if i.val=0 then 0 else h (i.val-1)
def entry (D : Mat N) (i j : Ix N) :=
  (if j=i then (if i.val=0 then (1:ℝ)/2 else 1) else 0) + if j< i then D i j else 0
def stop (i j : Ix N) := if i=Fin.last N then (if j=i then (1:ℝ)/2 else 0) else 0

lemma sum_entry (D M : Mat N) (h : ℕ → ℝ) (i : Ix N) :
    ∑ j,entry D i j*M i j=addRow D M h i-localLoss h i := by
  simp only [entry,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',Finset.mem_univ,
    ite_true,addRow,localLoss,firstSum]
  by_cases he : i.val=0
  · have ht : ∀ j : Ix N, ¬ j < i := fun j => by rw [Fin.lt_def,he];omega
    simp only [ht,ite_false,sum_const_zero,ite_eq_left he]
    ring
  simp [he]

lemma sum_stop (M : Mat N) :
    (∑ i, ∑ j, stop i j*M i j)=M (Fin.last N) (Fin.last N)/2 := by
  simp only [stop,ite_mul,zero_mul,sum_ite_eq',sum_ite_irrel,Finset.mem_univ,ite_true,sum_const_zero]
  ring

namespace Mass
variable (m : Mass N)
def raw (D : Mat N) (i j : Ix N) :=
  m.ζ i*entry D i j-stop i j-m.w i*(Y D m.pivot j-Y D i j)-m.Q i j
def coef (D : Mat N) (i j : Ix N) :=
  if j≤ i then m.raw D i j+(if j< i then m.raw D j i else 0) else 0
def cost (D M : Mat N) := ∑ i, ∑ j, m.coef D i j*M i j
def paid (h : ℕ → ℝ) := ∑ i, m.ζ i*localLoss h i

lemma fold (D : Mat N) (hs : symm M) :
    m.cost D M=∑ i, ∑ j,m.raw D i j*M i j := by
  have e (i j : Ix N) : m.coef D i j*M i j =
      (if j≤ i then m.raw D i j*M i j else 0)+(if j< i then m.raw D j i*M j i else 0) := by
    simp only [coef,hs i j]
    by_cases h : j ≤ i
    · rw [ite_eq_left h,ite_eq_left h,add_mul,ite_mul,zero_mul]
    simp [h,not_lt.mpr (not_le.mp h).le]
  rw [cost]
  simp only [e,sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => if j< i then m.raw D j i*M j i else 0),
    ←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j i with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
  rw [ite_eq_right (not_le.mpr h),ite_eq_left h,zero_add]
end Mass

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
