import Papers.JettyLimit
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}
namespace Free
variable (F : Free x y z k V W)
include F

omit F in
lemma early (h : V≤u) (hu : u≤W) : port k W V u=arr₀ k W u := by
  rw [port,start_right h,bow,join_left hu]
lemma late (h : W<u) : port k W V u=up u := by
  have hs : V<W := by rw [← F.west.left];exact reach_lt F.side (one_div_pos.mpr F.height)
  rw [port,start_right (hs.trans h).le,bow,joinAt,ite_eq_right (not_le.mpr h)]

lemma proj0 (u : ℝ) : u≤⟪g₀,port k W V u⟫ := by
  rcases le_total u V with h|h
  · rwa [F.root h,Hub.own]
  rw [← F.leg,leg₀,start_right h,F.west.dx₀]
lemma proj1 (u : ℝ) :
    u-⟪g₁ x y,port k W V u⟫≤(1-x)*shortfall (1/k) 1 u := by
  have hp := mul_nonneg (sub_nonneg.mpr F.small) (sf_nn (1/k) 1 u)
  rcases le_total u V with h|h
  · rw [F.root h,F.pair]
    exact (sub_nonpos.mpr h).trans hp
  rcases le_or_gt u W with hu|hu
  · rw [early h hu,F.west.pair₀,sub_self];exact hp
  rw [F.late hu,up,turn_dot]
  have hq : ⟪g₁ x y,g₀⟫=x := by simp [g₀,point]
  have hz : ⟪g₁ x y,point 0 1 0⟫=y := by simp [point]
  rw [hq,hz]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr F.small))
  rw [show 1-x=y*k by linarith [F.cent]]
  have hk := F.steep
  field_simp
  nlinarith only [congrArg (fun p => p*u) F.cent]

lemma proj2 (u : ℝ) : u-⟪g₂ z,port k W V u⟫≤ shortfall z W u := by
  rcases le_total u V with h|h
  · rw [F.root h,F.high]
    exact (sub_nonpos.mpr h).trans (sf_nn _ _ _)
  rcases le_or_gt u W with hu|hu
  · rw [early h hu,dot₂,arr₀,turn_component]
    simp only [show d₀ k 2=0 from rfl,show e₂ 2=1 from rfl,mul_zero,mul_one,zero_add]
    exact le_max_left _ _
  rw [F.late hu,dot₂,up,turn_component,shortfall,beyond F.side hu.le]
  simp [g₀,point]
end Free

end PL01.Family.TwoQuery.Pattern
