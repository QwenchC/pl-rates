import Papers.JettyLoss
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

lemma reach_nil (_h : 0<v) : reach v 0=v := by simp [reach]

lemma charge (ht : Continuous T) (ha : 0≤a)
    (he : ∀ u∈Icc (0:ℝ) R,u-⟪G,T u⟫≤a*shortfall z W u) :
    Limit T R G (a*bill z W R) := by
  intro s hs
  have hc : Continuous (fun u => u-⟪G,T u⟫) := continuous_id'.sub (continuous_const.inner ht)
  have hf : Continuous (fun u => a*shortfall z W u) := continuous_const.mul (sf_cont z W)
  refine (intervalIntegral.integral_mono_on hs.2 (hc.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (fun u hu => he u ⟨hs.1.trans hu.1,hu.2⟩)).trans ?_
  rw [bill,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s R)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hs.1 (fun _ _ => mul_nonneg ha (sf_nn _ _ _)))

lemma charge_one (ht : Continuous T)
    (he : ∀ u∈Icc (0:ℝ) R,u-⟪G,T u⟫≤ shortfall z W u) :
    Limit T R G (bill z W R) := by
  rw [← one_mul (bill z W R)]
  exact charge ht zero_le_one (fun u hu => by rw [one_mul];exact he u hu)

structure Free (x y z k V W : ℝ) : Prop extends Hub x y z k V where
  side : 0<W
  steep : 0<k
  width : 1/W^2=1+k^2

namespace Free
variable (F : Free x y z k V W)
include F
lemma west : West x y z k V W 0 k 0 1 :=
  ⟨F.toHub,F.side,F.width,le_rfl,(one_div_pos.mpr F.height).le,F.steep,by ring,
    le_rfl,F.steep.le,(reach_nil one_pos).symm⟩
lemma joint : reach 1 k=W := reach_eq one_pos F.side (by rw [F.width];norm_num)
lemma leg : leg₀ k W 0 k V=port k W V := by
  have hn : n₀ k 0 k=point 0 1 0 := by rw [n₀,div_self F.steep.ne',zero_div]
  unfold leg₀ way₀ port bow out₀ up
  rw [reach_nil F.side,hn]
lemma path (hR : R∈Icc (0:ℝ) 1) : Run (port k W V) 0 R := by
  have h := F.west.first.run
  rw [F.leg] at h
  exact ⟨hR.1,h.cont,fun t ht => h.norm t ⟨ht.1,ht.2.trans hR.2⟩⟩
lemma root (hu : u≤V) : port k W V u=stem k z V := by
  rw [← F.leg,leg₀,start_left hu,F.west.launch]
end Free

end PL01.Family.TwoQuery.Pattern
