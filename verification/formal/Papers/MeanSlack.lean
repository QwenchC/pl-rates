import Papers.Secant
/-! Paper V. Exact finite averages over an orthonormal basis. The argument does
not divide by d−1, so it includes dimension one. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative.OneQuery
open Module
variable {p ℓ e h α R r τ m b t : ℝ} {F : Smooth E} {x y g v u w z : E}

variable {d : ℕ} {U : OrthonormalBasis (Fin d) ℝ E} {W : Fin d → E}


omit [CompleteSpace E]

lemma charged (C : Lag α) (h0 : ⟪w,u⟫=0) (hw : ‖w‖ ≤ R) (z : E) :
    (1-α)*(R^2+‖z‖^2-2*R*‖strip u z‖) ≤ bracket α R w z := by
  have h1 : ⟪w,z⟫ ≤ R*‖strip u z‖ := by
    have he : ⟪w,strip u z⟫=⟪w,z⟫ := by
      rw [strip,inner_sub_right,real_inner_smul_right,h0,mul_zero,sub_zero]
    rw [← he]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))
  rw [bracket,norm_sub_sq_real]
  have ha := C.pos
  have hb := C.lt
  linear_combination 2*(1-α)*h1+α*(pow_le_pow_left₀ (norm_nonneg _) hw 2)

lemma sum_strips (U : OrthonormalBasis (Fin d) ℝ E) (z : E) :
    ∑ i, ‖strip (U i) z‖^2 = ((d:ℝ)-1)*‖z‖^2 := by
  have h : ∑ i, ⟪z,U i⟫^2=‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (Finset.sum_congr rfl (fun i _ => by rw [sq,real_inner_comm (U i) z])).trans
      (U.sum_inner_mul_inner z z)
  simp_rw [fun i => strip_sq (U.norm_eq_one i) z]
  rw [Finset.sum_sub_distrib,h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma sum_cost (hd : 0<d) (U : OrthonormalBasis (Fin d) ℝ E) (z : E) (R : ℝ) :
    2*R*(∑ i,‖strip (U i) z‖) ≤ ((d:ℝ)-1)*R^2+(d:ℝ)*‖z‖^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ))
    (fun i => ‖strip (U i) z‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sum_strips] at hc
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination 4*R^2*hc + sq_nonneg (((d:ℝ)-1)*R^2-(d:ℝ)*‖z‖^2)

theorem sum_bracket (C : Lag α) (hd : 0<d) (ho : ∀ i,⟪W i,U i⟫=0)
    (hw : ∀ i,‖W i‖ ≤ R) (z : E) :
    (1-α)*R^2 ≤ ∑ i,bracket α R (W i) z := by
  apply le_trans _ (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => charged C (ho i) (hw i) z))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,← Finset.mul_sum,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ C.gap.le
  linarith only [sum_cost hd U z R]

end Relative.OneQuery
end PL01.Family
