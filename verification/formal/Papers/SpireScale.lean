import Papers.SpireBase
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

variable {D₁ D₂ M₁ M₂ : Table}

lemma dot_scale (hd : ∀ i≤N,∀ j< i,D₁ i j=D₂ i j)
    (hm : ∀ i≤N,∀ j≤N, M₁ i j=r*M₂ i j) (hi : i≤N) (hj : j≤N) :
    dot D₁ M₁ i j=r*dot D₂ M₂ i j := by
  rw [dot,dot,mul_add,hm j hj i hi,mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [hd i hi a (mem_range.mp ha),hm j hj a ((mem_range.mp ha).le.trans hi)]
  ring

lemma debit_scale (hd : ∀ i≤N,∀ j< i,D₁ i j=D₂ i j)
    (hm : ∀ i≤N,∀ j≤N,M₁ i j=r*M₂ i j) (hi : i≤N) :
    debit D₁ M₁ i=r*debit D₂ M₂ i := by
  rw [debit,debit,hm 0 (by omega) 0 (by omega),mul_add,mul_sum,mul_div_assoc]
  congr 1
  exact sum_congr rfl fun a ha => dot_scale hd hm (by have := mem_range.mp ha;omega)
    (by have := mem_range.mp ha;omega)

lemma mark_scale (hd : ∀ i≤N,∀ j< i,D₁ i j=D₂ i j)
    (hm : ∀ i≤N,∀ j≤N,M₁ i j=r*M₂ i j) (hi : i≤N) (hj : j≤N) :
    mark D₁ M₁ i j=r*mark D₂ M₂ i j := by
  rw [mark,mark,hm j hj 0 (by omega),mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun a ha => dot_scale hd hm (by have := mem_range.mp ha;omega) hj

lemma res_scale (hd : ∀ i≤N,∀ j< i,D₁ i j=D₂ i j)
    (hm : ∀ i≤N,∀ j≤N,M₁ i j=r*M₂ i j) (hi : i≤N) (hj : j≤N) :
    residual D₁ M₁ i j=r*residual D₂ M₂ i j := by
  rw [residual,residual,debit_scale hd hm hj,debit_scale hd hm hi,mark_scale hd hm hi hj,
    mark_scale hd hm hj hj]
  ring

lemma lift_coe (M : Mat N) (hi : i≤N) (hj : j≤N) :
    lift M i j=M ⟨i,by omega⟩ ⟨j,by omega⟩ := lift_val M ⟨i,by omega⟩ ⟨j,by omega⟩

lemma base_coe (hi : i≤N) (hj : j≤N) :
    lift (base N) i j=paired (wt N) i j := by rw [lift_coe _ hi hj];rfl

lemma seed_coe (hi : i≤N) (hj : j≤N) : lift (seed N) i j=2*weight N*ref N i j := by
  rw [lift_coe _ hi hj,seed,Saddle.diag,ref]
  by_cases e : i=j
  · subst j
    simp [share,coeff,div_eq_mul_inv,mul_comm]
  simp [e]

lemma reference_gap (hk : k<N) (p : Ix N) : origin N k p=2*weight N*(off k p.val:ℝ) := by
  rw [origin,gap,←level_eq hk (Nat.le_of_lt_succ p.isLt),level]
  exact res_scale (fun _ hi _ hj => base_coe hi (hj.le.trans hi)) (fun _ h₁ _ h₂ => seed_coe h₁ h₂)
    hk.le (Nat.le_of_lt_succ p.isLt)

lemma proper (hk : k<N) : Center (share N) (free N k) (origin N k) := by
  have hn : 0<N := by omega
  refine ⟨share_pos hn,subset hk,?_⟩
  intro j hj
  rw [reference_gap hk]
  obtain ⟨h₁,h₂⟩ := free_mem.mp hj
  exact mul_pos (mul_pos (by norm_num) (wt_pos hn)) (Nat.cast_pos.mpr (by unfold off;omega))

end PL01.Family.Coin.Fixed.Core.Star
