import Papers.ActionProbe
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}


namespace Along
lemma dot (d x : E) (t : ℝ) : Along (fun _ z => ⟪d,z⟫) t x d 0 := by
  intro Z _ _
  simp_rw [inner_sub_right,sub_self,zero_div]
  exact tendsto_const_nhds

lemma half (x : E) (t : ℝ) : Along (fun _ z => ‖z‖^2/2) t x x 0 := by
  intro Z _ hs
  have h := hs.const_mul (-(1:ℝ)/2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with r
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  ring

lemma complementary (B : Sector E) (x : E) (t : ℝ) :
    Along (fun _ z => psi B z) t x (Q B x) 0 := by
  intro Z _ hs
  have h := hs.const_mul (-(1:ℝ)/2)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [right_pos] with r hr
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hr,norm_sub_rev x,
      show x-Z r= -(Z r-x) by abel,inner_neg_right]
    linarith only [psi_upper B x (Z r)]
  filter_upwards [right_pos] with r hr
  apply div_nonpos_of_nonpos_of_nonneg _ hr.le
  rw [show x-Z r= -(Z r-x) by abel,inner_neg_right]
  linarith only [psi_lower B x (Z r),sq_nonneg ‖Q B (Z r)-Q B x‖]
end Along
end PL01.Family.PG.Action
