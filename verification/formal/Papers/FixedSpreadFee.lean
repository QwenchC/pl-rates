import Papers.FixedEnd
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

variable {N : ℕ} {G H M T S : ℕ → E}

variable {o : ℕ}

variable {s : ℕ}
variable {d : ℝ}

def stepFee (N : ℕ) := off N+3*loose N+2*diag N
def previous (N i : ℕ) := rangeError N+(i:ℝ)*stepFee N
lemma step_nn (N : ℕ) : 0 ≤ stepFee N := by
  unfold stepFee
  linarith only [off_nn N,loose_nn N,diag_nn N]
lemma previous_nn (N i : ℕ) : rangeError N ≤ previous N i :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (step_nn N))

namespace Scene
variable (m : Scene F N δ)
include m

lemma compare_fee (hj : j < i) (hi : i<N) :
    fee F (loc F N i) (loc F N j) ≤ fee F (loc F N (i-1)) (loc F N j)+
      ⟪gp F N j,partialSum F N i⟫+stepFee N*√δ := by
  let T := loc F N
  let G := gp F N
  have ho : 1 ≤ i := by omega
  have ht : tip F (T (i-1))-tip F (T i)= -(G i+(2:ℝ) • partialSum F N i) := by
    change T (i-1)+G (i-1)-(loc F N i+G i)=_
    rw [position _ ho hi,tip]
    unfold T G gp loc gradients
    abel
  have he := next_support F (T i) (T (i-1)) (T j)
  rw [ht,show negGrad F (T i)=G i by rfl,show negGrad F (T j)=G j by rfl,
    inner_neg_right,inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,real_inner_smul_right] at he
  unfold T G at he
  unfold stepFee
  linarith only [he,m.supports (loc F N (i-1)) (loc F N i),
    (abs_le.mp (m.ortho (hj.le.trans hi.le) hi.le hj.ne)).2,
    (abs_le.mp (m.on_diag ho hi)).1,(abs_le.mp (m.before_axis hj hi.le)).2,
    (abs_le.mp (m.later le_rfl hi.le)).1]

lemma forward (hj : j ≤ i) (hi : i<N) :
    fee F (loc F N i) (loc F N j) ≤
      ⟪gp F N j,bundle N 0 i (gp F N)⟫+previous N i*√δ := by
  induction i,hj using Nat.le_induction with
  | base =>
    rw [self_fee]
    linarith only [(abs_le.mp (m.crossing le_rfl hi.le 0)).1,
      mul_le_mul_of_nonneg_right (previous_nn N j) m.root.1.le]
  | succ i hj ih =>
    have hh := m.compare_fee (Nat.lt_succ_of_le hj) hi
    rw [Nat.succ_sub_one] at hh
    rw [cumulative,inner_add_right,previous,Nat.cast_add,Nat.cast_one]
    have hx := ih (by omega)
    rw [previous] at hx
    unfold partialSum at hh
    linarith only [hh,hx]

end Scene

end Coin.Fixed
end PL01.Family
