import Papers.RaftResult
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {p h b d h' b' d' : ℝ}
open scoped RealInnerProductSpace

def radius (F : Smooth E) (x : E) := √(2*F.f x)

lemma nonneg (H : Lift.convexPL p F) (x : E) : 0≤F.f x :=
  H.2.2.1 (mem_range_self _)

lemma size_sq (H : Lift.convexPL p F) (x : E) : radius F x^2=2*F.f x :=
  Real.sq_sqrt (mul_nonneg two_pos.le (nonneg H x))

lemma rad_nonneg (F : Smooth E) (x : E) : 0≤radius F x := Real.sqrt_nonneg _

lemma grad (H : Lift.convexPL p F) (x : E) : ‖F.g x‖≤radius F x := by
  have h := upper_quad F x (x-F.g x)
  rw [sub_self,norm_zero] at h
  apply le_of_sq_le_sq _ (rad_nonneg F x)
  rw [size_sq H]
  linarith [nonneg H (x-F.g x)]

lemma distance (H : Lift.convexPL p F) (x y : E) : radius F x≤radius F y+‖x-y‖ := by
  apply le_of_sq_le_sq _ (add_nonneg (rad_nonneg F y) (norm_nonneg _))
  have he := upper_quad F y x
  rw [show x-(y-F.g y)=F.g y+(x-y) by abel,norm_add_sq_real] at he
  have hk := (le_trans (le_abs_self _) (abs_real_inner_le_norm (F.g y) (x-y))).trans
    (mul_le_mul_of_nonneg_right (grad H y) (norm_nonneg _))
  rw [add_sq,size_sq H,size_sq H]
  linarith only [he,hk]

theorem lipschitz (H : Lift.convexPL p F) : LipschitzWith 1 (radius F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
  simp only [NNReal.coe_one,one_mul]
  have h := distance H y x
  rw [norm_sub_rev] at h
  rw [abs_le]
  constructor <;> linarith [distance H x y]

end PL01.Family.TwoQuery.Slate.Decimals
