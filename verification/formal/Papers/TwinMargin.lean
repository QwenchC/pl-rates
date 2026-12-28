import Papers.TwinBase
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀

lemma full : 2*(p.val:ℝ)-1<weight N-1 := by
  have he : (N:ℝ)=2*(p.val:ℝ) := by exact_mod_cast D₀.width
  have h := half_sq
  rw [weight] 
  nlinarith only [he,h,Fixed.mid.1]

omit D₀ in
lemma gap_sum :
    Core.width N p.val=∑ j : Ix N,coeff N j*(off p.val j.val : ℝ) := by
  rw [Core.width,←Fin.sum_univ_eq_sum_range]
  rfl

lemma width_small : 2*Core.width N p.val<(weight N-1)^2 := by
  have h₁ := D₀.full
  have he : (weight N-1)^2=∑ j : Ix N,(if j=p then (0:ℝ) else (weight N-1)*coeff N j) := by
    have h := total_coeff (show 0<N by have := D₀.len;omega)
    unfold Saddle.total at h
    rw [←add_sum_erase _ _ (mem_univ p),ite_eq_left rfl,zero_add]
    rw [show (∑ j∈Finset.univ.erase p,(if j=p then (0:ℝ) else (weight N-1)*coeff N j)) =
        (weight N-1)*∑ j∈Finset.univ.erase p,coeff N j by
      rw [mul_sum];exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1]
    rw [sum_erase_eq_sub (mem_univ _),h,D₀.top,sq]
  let f := fun j : Ix N => coeff N j*(off p.val j.val:ℝ)
  have h₂ (j : Ix N) (hj : j≠p) : f j+f (Fin.revPerm j)<(weight N-1)*coeff N j := by
    have hl : (off p.val j.val:ℝ)+off p.val j.rev.val+1≤2*(p.val:ℝ) := by
      have hn : off p.val j.val+off p.val j.rev.val+1≤2*p.val := by
        have hw := D₀.width
        have hp := D₀.pos
        have hj' := j.isLt
        rw [Fin.val_rev]
        unfold off
        omega
      exact_mod_cast hn
    have h₃ : (off p.val j.val:ℝ)+off p.val j.rev.val<weight N-1 := by linarith
    change coeff N j*_+coeff N j.rev*_<_
    rw [reverse_wt,←mul_add,mul_comm]
    exact mul_lt_mul_of_pos_right h₃ (coeff_pos j)
  rw [gap_sum,two_mul,he]
  change (∑ j,f j)+(∑ j,f j)<_
  conv_lhs => rhs;rw [←Equiv.sum_comp Fin.revPerm f]
  rw [←sum_add_distrib]
  apply sum_lt_sum
  · intro j _
    by_cases hp : j=p
    · subst j
      have hr : p.rev=p := by ext;rw [Fin.val_rev];have := D₀.width;omega
      change f p+f p.rev≤_
      simp [hr,f,off]
    rw [ite_eq_right hp]
    exact (h₂ j hp).le
  have hj : (0 : Ix N)≠p := ne_of_lt (show (0 : Ix N)<p from D₀.pos)
  exact ⟨0,mem_univ _,by rw [ite_eq_right hj];exact h₂ 0 hj⟩

lemma fine : 2*widthL p*(1+widthL p)<weight N*(weight N-1)-Core.width N p.val := by
  have h := D₀.width_small
  rw [←D₀.count] at h ⊢
  linarith only [h]
end EvenPair

end PL01.Family.Coin.Fixed.Core.Star
