import Papers.ZephyrPeak
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

namespace Beta
open PL01.Family.TwoQuery.Slate.Beta

lemma left_val : lowPin.val∈Icc Slate.Gamma.mark Slate.Beta.mark :=
  ⟨span.1.le,window.1.le.trans range.2.le⟩
lemma right_val : highPin.val∈Icc Slate.Gamma.mark Slate.Beta.mark :=
  ⟨range.1.le.trans window.2.le,span.2.le⟩
lemma xlo : 0<lowPin.val := by norm_num [Pin.val,lowPin]
lemma xhi : 0<highPin.val := peak_pos.trans window.2

lemma root_left : baseline lowPin.val<908440243737175862/10^18 := by
  have he := common.below checked002.toTested upperRoot leftPath
  rw [rootShift_eq,sub_neg] at he
  exact he
lemma root_right : 908440243737175858/10^18<baseline highPin.val := by
  have he := common.above checked002.toTested lowerRoot rightPath
  rw [rootShift_eq,sub_pos] at he
  exact he

lemma value (hx : x∈Icc Slate.Gamma.mark Slate.Beta.mark) :
    objective (ratio x)=(shape x).Q := by
  have ht := (ordered.1.trans ordered.2.1).trans_le hx.1
  have h : ratio x∈partI p₂ p₁ :=
    ⟨⟨ratio_le (ordered.1.trans ordered.2.1).le hx.1,ratio_le ht.le hx.2⟩,
      ratio_pos ht,ratio_lt _⟩
  simpa only [objective,coord_ratio ht.le] using (thirdMatch h).1

lemma q_left : objective (ratio lowPin.val)<653277882288194386/10^18 := by
  have he := common.below checked002.toTested upperQ leftPath
  rw [levelShift_eq,sub_neg] at he
  rw [value left_val,Chart.Q,div_lt_iff₀ (Slate.Beta.solve left_val).1.inv_gt]
  exact he
lemma q_right : 653277882288194379/10^18<objective (ratio highPin.val) := by
  have he := common.above checked002.toTested lowerQ rightPath
  rw [levelShift_eq,sub_pos] at he
  rw [value right_val,Chart.Q,lt_div_iff₀ (Slate.Beta.solve right_val).1.inv_gt]
  exact he
end Beta

lemma baseline_decreasing : StrictAntiOn Profile.root (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
    (fun _ h => (Profile.deriv h).continuousAt.continuousWithinAt)
  intro p hp
  have hu := interior_subset hp
  obtain ⟨ha,hb⟩ := mem_Ioo.mp hu
  have hc := sub_pos.mpr hb
  have hz := Profile.pos (Ioo_subset_Ico_self hu)
  rw [(Profile.deriv hu).deriv,Profile.velocity]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

theorem peak_digits : peak∈Ioo (501259749254404/10^16) (501259749254405/10^16) := by
  exact ⟨lt_trans (by norm_num [ratio,Beta.lowPin,Pin.val]) (ratio_mono Beta.xlo.le Beta.window.1),
    (ratio_mono peak_pos.le Beta.window.2).trans (by norm_num [ratio,Beta.highPin,Pin.val])⟩

end PL01.Family.TwoQuery.Slate.Profit
