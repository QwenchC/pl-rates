import Family.Tail
/-! Equality in the contact argument forces the supporting displacement to vanish. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
lemma rigid (hm : 0 < κ.m) {w : ℝ} {T p D : E}
    (ht : ‖T‖ = 1) (htp : w*⟪p,T⟫ ≤ -(w^2))
    (hD : κ.a*⟪p,D⟫ ≤ 2*κ.m*w*⟪T,D⟫)
    (he : ‖p-κ.m • D‖^2 ≤ w^2+2*κ.a*⟪p,D⟫-κ.a*κ.m*‖D‖^2) :
    D = 0 ∧ p = -(w • T) := by
  let c := p+w • T
  have hc : ‖c‖^2 ≤ ‖p‖^2-w^2 := by
    unfold c
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ht]
    linarith only [htp]
  suffices hd : D = 0 by
    subst D
    simp only [smul_zero,sub_zero,inner_zero_right,mul_zero,add_zero,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at he
    have hz : c = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c])
    exact ⟨rfl,eq_neg_of_add_eq_zero_left hz⟩
  by_contra hN
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
  have ha := κ.ha
  have hA := κ.hA
  have he' : (2*κ.m+κ.a)*⟪p,D⟫ ≤ 2*κ.m*⟪c,D⟫ := by
    rw [show c=p+w • T from rfl,inner_add_left,real_inner_smul_left]
    linarith only [hD]
  have hq := sq_nonneg ‖(2*κ.m+κ.a) • c - (2*κ.m*(κ.a+κ.m)) • D‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*κ.m+κ.a),
    abs_of_pos (by positivity : 0 < 2*κ.m*(κ.a+κ.m))] at hq
  have hm2 := show 0 < (2*κ.m+κ.a)^2 by positivity
  have h1 := mul_le_mul_of_nonneg_left he' (show 0 ≤ 2*(2*κ.m+κ.a)*(κ.a+κ.m) by positivity)
  have h2 := mul_pos (show 0 < κ.m*(κ.a+κ.m)*κ.a^2 by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hN))
  linarith only [hq,h1,h2,mul_le_mul_of_nonneg_left hc hm2.le,mul_le_mul_of_nonneg_left he hm2.le]

end PL01.Family.Ties
