import Family.WPrice
/-! Global supporting quadratics, including the two scalar branches. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
lemma left_floor (H : Valid p ℓ) (hs : p ≤ s) (hs' : s≤1) (hr : 0≤left s h e)
    (hv : factorSq p ℓ h e=(left s h e)^2) : HasFloor p ℓ h e := by
  refine ⟨left s h e,1,s,hv,hr,⟨hs,hs'⟩,⟨by norm_num,le_rfl⟩,?_⟩
  intro k t _ ht
  have ht' : |1-t-1|≤t := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht]
  apply le_trans _ (unique (sharp H ht k).1 (rescaled_hit H ht hs hs' ht' k))
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (H.hp.le.trans hs))
    (sq_nonneg ((k-h)-(k*t-h*e)))
  unfold minor left
  linarith only [h0]

lemma right_floor (H : Valid p ℓ) (hh : 1<h) (he : 0≤e)
    (hv : factorSq p ℓ h e=(right h e)^2) : HasFloor p ℓ h e := by
  refine ⟨right h e,-1,1,hv,(right_pos hh he).le,⟨H.hp',le_rfl⟩,⟨le_rfl,by norm_num⟩,?_⟩
  intro k t _ ht
  have ht' : |1+t-1|≤t := by rw [add_sub_cancel_left,abs_of_nonneg ht]
  apply le_trans _ (unique (sharp H ht k).1 (rescaled_hit H ht H.hp' le_rfl ht' k))
  have h0 := mul_nonneg (sub_nonneg.mpr H.hp') (sq_nonneg ((k-h)+(k*t-h*e)))
  unfold minor right
  linarith only [h0]

lemma small_floor (H : Valid p ℓ) (hh : 0≤h) (hh' : h≤1) (he : 0≤e) :
    HasFloor p ℓ h e := by
  rcases le_total e 1 with h0|h0
  · apply left_floor H le_rfl H.hp' _ (small_eq H hh hh' he h0)
    unfold left
    linarith only [hh',mul_le_of_le_one_right (mul_nonneg hh (sub_nonneg.mpr h0)) H.hp',
      mul_nonneg hh he]
  apply left_floor H H.hp' le_rfl
  · unfold left
    linarith only [mul_nonneg hh (sub_nonneg.mpr h0)]
  rw [uncontrolled H h0,amp,abs_of_nonneg (sub_nonneg.mpr hh'),abs_of_nonneg hh,left]
  ring

lemma edge_floor (H : Valid p ℓ) (hi : ¬ Interior p ℓ) (hh : 1<h) (he : 0≤e) :
    HasFloor p ℓ h e := by
  have hv := strong_eq H hi hh he
  rcases le_total (left p h e) (right h e) with h0|h0
  · rw [bench,max_eq_right h0] at hv
    exact right_floor H hh he hv
  rw [bench,max_eq_left h0] at hv
  exact left_floor H le_rfl H.hp' ((right_pos hh he).le.trans h0) hv

theorem all_floor (H : Valid p ℓ) (hh : 0≤h) (he : 0≤e) : HasFloor p ℓ h e := by
  rcases le_or_gt h 1 with h1|h1
  · exact small_floor H hh h1 he
  by_cases hi : Interior p ℓ
  · obtain ⟨α,ha,hw⟩ := effective H h1 he
    rcases lt_or_ge (adjusted α h-1) (boundary (param (ha.inside hi))) with hd|hd
    · exact tilted_floor hi h1 he ha hw hd
    have ht := ha.hgt h1
    have hr : price p ℓ h α=(adjusted α h-1)^2 := by
      rw [price,rate_interior (ha.inside hi) (zero_lt_one.trans ht),factor_high _ hd]
    have h0 := ha.amplitude h1 he hw (sub_nonneg.mpr ht.le) hr
    have hu : adjusted α h-1=right h e := by
      unfold right
      linarith only [ha.right_sub (h:=h),h0]
    apply right_floor H h1 he
    rw [ha.solves H he hw,hr,hu]
  exact edge_floor H hi h1 he

end Relative
end PL01.Family
