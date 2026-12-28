import Papers.QuartzAccept
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Upper.Data} {r : Bool} {a b t u v : ℝ}

namespace Reference
variable (H : Y.Good)
include H
lemma short (r : Bool) (t : ℝ) : (path Y r t).r≤Y.row.R := by
  have h := H.loss
  have hr : Y.row.r≤Y.row.R := by
    apply (sq_le_sq₀ (reach_pos H.eb Y.K).le (reach_pos one_pos Y.row.α).le).mp
    change Y.row.r^2≤Y.row.R^2
    rw [H.frame.rsq,H.frame.Rsq]
    change Y.e^2*Y.r2≤Y.R2
    rw [sq]
    exact (sub_pos.mp (show 0<Y.R2-Y.e*Y.e*Y.r2 from h)).le
  change Pattern.reach (√(Y.row.b^2)) Y.row.β≤Y.row.R
  rw [Real.sqrt_sq H.eb.le]
  exact hr

lemma range (ht : t∈Icc (0:ℝ) 1) : loc Y false t≤Y.B^2 := by
  have hh := sub_nonneg.mpr H.ratio.le
  simp only [loc,dist,Bool.false_eq_true,ite_false,← sq]
  linarith [mul_le_of_le_one_right hh ht.2]
lemma left (b : Record Y true a) : head Y.row := by
  let v := Y.e*Y.X/(19/100)
  have hv : v∈Icc (0:ℝ) 1 := ⟨div_nonneg (mul_pos H.pos H.X).le (by norm_num),
    (div_le_one (by norm_num : (0:ℝ)<19/100)).mpr (b.extend H).le⟩
  have hx (t : ℝ) (ht : t∈Icc (0:ℝ) v) : loc Y true t≤Y.B^2 := by
    simp only [loc,dist,ite_true]
    linarith [H.ratio,ht.1]
  apply (b.through H hv hx).first H.root (initial H true)
  have hh : loc Y true v=0 := by
    unfold v
    rw [loc,dist,ite_eq_left rfl,mul_div_cancel₀ _ (by norm_num : (19/100:ℝ)≠0)]
    ring
  change Y.e*Y.e*loc Y true v=0
  rw [hh,mul_zero]
lemma right (b : Record Y false a) : tail Y.row Y.row.d := by
  have h₁ := right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)
  have hh := b.through H h₁ (fun _ ht => range H ht)
  rw [← initial H false]
  apply hh.finish H.root
  have hg := b.good H h₁
  have he : (path Y false 1).x=(path Y false 1).B := by
    change Y.e*Y.e*loc Y false 1=(Y.e*Y.B)^2
    simp [loc,dist];ring
  have ht : 0≤(path Y false 1).t := mul_nonneg H.pos.le ((oldT_eq _).trans_gt H.T).le
  exact hg.dock H.root he ht (length H _ _ _) (short H _ _) (before H _ _)
    (hg.free.raise H.root.alpha (b.price H h₁ he.le))
end Reference

end PL01.Family.TwoQuery.Slate.Motion.High
