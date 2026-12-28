import Papers.LoomEdit
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma cost_change (D M : Mat N) (hq : q<p) (hk : k≤N) :
    debit (lift (D+bump p q)) (lift M) k=
      debit (lift D) (lift M) k+hit p k*M p q := by
  have h : ∑ l∈Finset.range k,dot (lift (D+bump p q)) (lift M) (l+1) (l+1)=
      ∑ l∈Finset.range k,(dot (lift D) (lift M) (l+1) (l+1)+
       if l+1=p.val then lift M (l+1) q.val else 0) := by
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    exact dot_change _ _ hq (by omega) (by omega)
  have he := sum_hit (p:=p) (i:=k) (lt_of_le_of_lt (Nat.zero_le q.val) hq)
    (fun j => lift M j q.val)
  rw [debit,debit,h,sum_add_distrib,he,lift_val]
  ring

lemma mark_change (D M : Mat N) (hq : q<p) (hk : k≤N) (i : Ix N) :
    mark (lift (D+bump p q)) (lift M) k i.val=
      mark (lift D) (lift M) k i.val+hit p k*M i q := by
  have h : ∑ l∈Finset.range k,dot (lift (D+bump p q)) (lift M) (l+1) i.val=
      ∑ l∈Finset.range k,(dot (lift D) (lift M) (l+1) i.val+
       if l+1=p.val then lift M i.val q.val else 0) := by
    refine sum_congr rfl fun j hj => ?_
    exact dot_change _ _ hq ((mem_range.mp hj).trans_le hk) (Nat.le_of_lt_succ i.isLt)
  have he := sum_hit (p:=p) (i:=k) (lt_of_le_of_lt (Nat.zero_le q.val) hq)
    (fun _ => lift M i.val q.val)
  rw [mark,mark,h,sum_add_distrib,he,lift_val]
  ring

lemma gap_change (D M : Mat N) (hq : q<p) (hk : k≤N) :
    gap k (D+bump p q) M=gap k D M+impact k M p q := by
  funext i
  have hi := Nat.le_of_lt_succ i.isLt
  simp only [Pi.add_apply,gap,residual,cost_change _ _ hq hi,cost_change _ _ hq hk,
    mark_change _ _ hq hk,mark_change _ _ hq hi,impact]
  ring

lemma dot_add (U V W : Row N) : dotV U (V+W)=dotV U V+dotV U W := by
  simp only [dotV,Pi.add_apply,mul_add,sum_add_distrib]

lemma taxD_eq (h : q<p) (hk : k≤N) (δ m : ℝ) (A : Jet (Ix N)) (D M : Mat N) :
    taxD k δ m A D M p q=
    2*m^2*(δ^2*hit p k*M p q+A.t/Saddle.total A.first*δ*dotV (theta A) (impact k M p q)) := by
  rw [taxD,tariff,tariff,debitAt,debitAt,cost_change _ _ h hk,gap_change _ _ h hk,
    Saddle.bound,Saddle.bound,dot_add]
  ring

end PL01.Family.Coin.Fixed.Core.Star
