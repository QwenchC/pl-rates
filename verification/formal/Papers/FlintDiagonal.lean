import Papers.FlintTransform
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

lemma column_form (hk : k≤N) (h : q<p) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (M : Mat N) :
    column k δ B A M p q=(1-earn B*δ^2*hit p k)*M p q-
      stick δ B A*dotV (theta A) (impact k M p q) := by
  rw [column,taxD_eq h hk,earn,stick,earn]
  ring

lemma diagonal_impact (hk : k≤N) (h : q<p) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (j : Ix N) :
    column k δ B A (atom j j) p q=
      if q=j ∧ p.val≤k then -stick δ B A*theta A j else 0 := by
  have hx : atom j j p q=0 := by
    rw [atom,ite_eq_left rfl,bump]
    split_ifs <;> first | rfl | grind
  rw [column_form hk h,hx,mul_zero,zero_sub,dotV,sum_eq_single_of_mem j (mem_univ _)]
  · rw [impact,hx,atom,ite_eq_left rfl,bump,ite_eq_left rfl]
    by_cases hj : q=j
    · subst q
      rw [hit,hit,ite_eq_right (show ¬p.val≤j.val from not_le.mpr h)]
      split_ifs <;> first | ring1 | tauto
    simp [hj]
  intro i _ hi
  rw [impact,hx]
  simp [atom,bump,hi]

lemma tilt_value (K : Couple N p.val) (q j : Ix N) (δ : ℝ) :
    lowerProd (tweak K p q δ) (column p.val δ (K.block δ) (K.row δ) (atom j j))=
      if j<p then δ*tilt K p q δ j else 0 := by
  have h (i : Ix N) : (∑ l : Ix N, if l< i then tweak K p q δ i l*
      column p.val δ (K.block δ) (K.row δ) (atom j j) i l else 0)=
      (if j< i ∧ i.val≤p.val then tweak K p q δ i j*(-stick δ (K.block δ) (K.row δ)*theta (K.row δ) j)
        else 0) := by
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · by_cases hj : j< i
      · rw [ite_eq_left hj,diagonal_impact K.hk.le hj]
        simp [hj,mul_ite]
      simp [hj]
    intro l _ hl
    by_cases he : l< i
    · rw [ite_eq_left he,diagonal_impact K.hk.le he];simp [hl]
    simp [he]
  rw [lowerProd]
  simp only [h]
  by_cases hj : j<p
  · rw [ite_eq_left hj,tilt,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · unfold stick Couple.factorD
      ring
    ring
  rw [ite_eq_right hj]
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (fun he => hj (he.1.trans_le (show i≤p from he.2)))

end PL01.Family.Coin.Fixed.Core.Star.Fair
