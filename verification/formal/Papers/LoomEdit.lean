import Papers.SpireUpper
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

def hit (p : Ix N) (k : ℕ) := if p.val≤k then (1:ℝ) else 0
def impact (k : ℕ) (M : Mat N) (p q : Ix N) : Row N :=
  fun i => (hit p i.val-hit p k)*(M p q-M i q)

lemma lift_bump (p q : Ix N) (hi : i≤N) (hj : j≤N) :
    lift (bump p q) i j=if i=p.val then (if j=q.val then 1 else 0) else 0 := by
  rw [lift_coe _ hi hj,bump]
  simp only [Fin.ext_iff]

lemma plus_lift (D M : Mat N) (i j : ℕ) :
    lift (D+M) i j=lift D i j+lift M i j := rfl

lemma dot_change (D M : Mat N) (hq : q<p) (hi : i≤N) (_hj : j≤N) :
    dot (lift (D+bump p q)) (lift M) i j=dot (lift D) (lift M) i j+
      (if i=p.val then lift M j q.val else 0) := by
  have h₁ : ∑ l∈Finset.range i,lift (bump p q) i l*lift M j l=
      if i=p.val then lift M j q.val else 0 := by
    by_cases e : i=p.val
    · subst i
      rw [ite_eq_left rfl,sum_eq_single_of_mem q.val (mem_range.mpr hq)]
      · rw [lift_val,bump,ite_eq_left rfl,ite_eq_left rfl,one_mul]
      intro a ha ea
      rw [lift_bump _ _ hi ((mem_range.mp ha).le.trans hi),ite_eq_left rfl,ite_eq_right ea,zero_mul]
    rw [ite_eq_right e]
    exact sum_eq_zero fun a ha => by
      rw [lift_bump _ _ hi ((mem_range.mp ha).le.trans hi),ite_eq_right e,zero_mul]
  simp only [dot,plus_lift,add_mul,sum_add_distrib,h₁,add_assoc]

lemma sum_hit {i : ℕ} (hp : 0<p.val) (f : ℕ → ℝ) :
    (∑ l∈Finset.range i,if l+1=p.val then f (l+1) else 0) = hit p i*f p.val := by
  by_cases h₁ : p.val≤ i
  · rw [hit,ite_eq_left h₁,one_mul,sum_eq_single_of_mem (p.val-1) (mem_range.mpr (by omega))]
    · rw [show p.val-1+1=p.val by omega,ite_eq_left rfl]
    exact fun a _ ha => ite_eq_right (by omega)
  rw [hit,ite_eq_right h₁,zero_mul]
  exact sum_eq_zero fun a ha => ite_eq_right (by have := mem_range.mp ha;omega)

end PL01.Family.Coin.Fixed.Core.Star
