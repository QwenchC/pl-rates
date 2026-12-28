import Papers.FixedRows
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

def bills (F : Smooth E) (T : ℕ → E) (i : ℕ) :=
  ∑ j ∈ Finset.range i, fee F (T j) (T (j+1))

lemma bills_pos (h : Supports F) (T : ℕ → E) (i : ℕ) : 0 ≤ bills F T i :=
  Finset.sum_nonneg fun _ _ => h _ _

lemma paid (h : Supports F) (T : ℕ → E) (hi : i<N) :
    fee F (T i) (T (i+1)) ≤ bills F T N :=
  Finset.single_le_sum (f:=fun j => fee F (T j) (T (j+1))) (fun _ _ => h _ _)
    (Finset.mem_range.mpr hi)

lemma credit_step (hf : negGrad F y=U)
    (ht : y=tip F x+(2*c) • V+X) :
    credit F x-credit F y =
      fee F x y+‖V+c • U‖^2-‖V‖^2+(1-c^2)*‖U‖^2+⟪U,X⟫ := by
  have he : x+negGrad F x-(y+U) = -((2*c) • V+X+U) := by rw [ht,tip];abel
  rw [fee,hf,he,norm_add_sq_real,inner_neg_right,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm U V,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

def toll (G : ℕ → E) (k l : ℕ) (t : ℝ) (i : ℕ) :=
  if k ≤ i then t*⟪G k,G l⟫ else 0
omit [CompleteSpace E] in
lemma toll_step (G : ℕ → E) (k l i : ℕ) (t : ℝ) :
    toll G k l t (i+1)=toll G k l t i+⟪G (i+1),if k=i+1 then t • G l else 0⟫ := by
  unfold toll
  by_cases he : k=i+1
  · simp [he,real_inner_smul_right]
  have hi : k ≤ i+1 ↔ k ≤ i := by omega
  simp [hi,he]

lemma ledger (h : l<k) (hn : 0<N) (hi : i ≤ N) (hf : ∀ j, negGrad F (T j)=G j)
    (ht : ∀ j,T j=place (vary N k l t) G j) :
    F.f 0-credit F (T i) = ‖front N G (i+1)‖^2+bills F T i+toll G k l t i+
      if i=N then ‖G i‖^2/2 else 0 := by
  induction i with
  | zero =>
    have hz : T 0=0 := by simp [ht,place]
    have hg := hf 0
    rw [hz] at hg
    simp only [hz,credit,hg,real_inner_self_eq_norm_sq,front,Nat.zero_add,Finset.range_one,
      Finset.sum_singleton,wt_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,half_sq,
      bills,Finset.range_zero,Finset.sum_empty,toll,ite_eq_right (show ¬k ≤ 0 by omega)]
    rw [ite_eq_right hn.ne]
    ring
  | succ i ih =>
    have ht' : T (i+1)=tip F (T i)+(2*wt N (i+1)) • front N G (i+1)+
        (if k=i+1 then t • G l else 0) := by
      rw [tip,hf,ht,ht,varied_step h hi]
    have he := credit_step (hf (i+1)) ht'
    have hv := ih (by omega)
    rw [ite_eq_right (by omega : i≠N)] at hv
    rw [front_step N G (i+1),toll_step,show bills F T (i+1)=bills F T i+
      fee F (T i) (T (i+1)) from Finset.sum_range_succ _ _]
    rw [wt_node,node] at he ⊢
    by_cases hq : i+1=N
    · rw [ite_eq_left hq,half_sq] at he
      rw [ite_eq_left hq,ite_eq_left hq]
      linarith only [hv,he]
    rw [ite_eq_right hq] at he ⊢
    rw [ite_eq_right hq]
    linarith only [hv,he]

end Coin.Fixed
end PL01.Family
