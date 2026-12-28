import Papers.TwinPay
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

lemma form_expand (h : symm M) (U : Row N) :
    form M U U=∑ i : Ix N, (U i^2*M i i+firstSum i (fun j => 2*U i*U j*M i j)) := by
  let F (i j : Ix N) := if j< i then U i*U j*M i j else 0
  have e (i j) : U i*(M i j*U j)=F i j+F j i+if j=i then U i^2*M i i else 0 := by
    unfold F
    rcases lt_trichotomy j i with h₁|he|h₁
    · rw [ite_eq_left h₁,ite_eq_right (not_lt_of_ge h₁.le),ite_eq_right h₁.ne]
      ring
    · subst j
      simp
      ring
    rw [ite_eq_left h₁,ite_eq_right (not_lt_of_ge h₁.le),ite_eq_right h₁.ne',h j i]
    ring
  have hh (i) : firstSum i (fun j => 2*U i*U j*M i j)=(∑ j, F i j) + ∑ j,F i j := by
    rw [firstSum,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold F
    split <;> ring
  simp only [form,act,mul_sum,e,sum_add_distrib,sum_ite_eq',Finset.mem_univ,ite_true,hh]
  rw [sum_comm (f:=fun i j => F j i)]
  ring

lemma form_base (h : symm M) : form M (coeff N) (coeff N)=meanLoss (base N) M := by
  rw [form_expand h,score_fin]
  rfl

lemma basic_score (ho : triangular O) :
    meanLoss (base N) (basic O)=0 := by
  rw [score_fin]
  refine sum_eq_zero fun p _ => ?_
  have he :
      firstSum p (fun j => base N p j*basic O p j)=firstSum p (fun j => 2*coeff N p*coeff N j*O p j) := by
    rw [firstSum,firstSum]
    refine sum_congr rfl fun j _ => ?_
    split
    next h => rw [basic,strain_entry h,base]
    rfl
  rw [he,basic_diag]
  by_cases hp : coeff N p=1
  · rw [hp];ring
  have hz : firstSum p (fun j => 2*coeff N p*coeff N j*O p j)=0 := by
    refine sum_eq_zero fun j _ => ?_
    split
    next h =>
      have ho' : O p j=0 := by
        by_contra e
        have he := (ho p j e).2
        have hv : 0<p.val := lt_of_le_of_lt (Nat.zero_le j.val) h
        exact hp (by rw [coeff,wt,ite_eq_right hv.ne',node,ite_eq_right he.ne])
      simp only [ho',mul_zero]
    rfl
  rw [hz];ring

lemma drift_basic (ho : triangular O) : drift (basic O)=0 := by
  have h : symm (basic O) := strain_symm _ _ _ _
  have hk := (form_base h).trans (basic_score ho)
  calc
    drift (basic O) = form (basic O) (coeff N) (coeff N)/(2*weight N)^2 := by
      rw [drift,form,form,Finset.sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [act_share,share]
      ring
    _=0 := by rw [hk,zero_div]

end PL01.Family.Coin.Fixed.Core.Star
