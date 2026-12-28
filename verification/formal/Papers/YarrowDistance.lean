import Papers.WillowJump
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
  {x y s t : ℝ} {u v : Point A} {W V : ℝ → Point A}

lemma lift_norm (u : Point A) : ‖lift u‖=‖u‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa [lift] using (norm_le_pi_norm u i)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa [lift] using (norm_le_pi_norm (lift u) i)

lemma lift_sub (u v : Point A) : lift (u-v)=lift u-lift v := by
  ext1 i
  simp [lift]

namespace Patch
def normedPoint (D : Patch A) (x : ℝ) (v : Point A) : Point A :=
  fun i => (v i-D.centerline x i)/D.r
def normalMap (D : Patch A) : State A →L[ℂ] State A :=
  ((D.r:ℂ)⁻¹ • D.M).toContinuousLinearMap
def factorBound (D : Patch A) := D.r*(2*‖D.normalMap‖)

namespace Tested
variable (H : D.Tested F)
include H

lemma normed_eq (x : ℝ) (v : Point A) :
    D.realPoint (D.coord x) (D.normedPoint x v)=v := by
  funext i
  change D.centerline x i+D.r*((v i-D.centerline x i)/D.r)=_
  rw [mul_div_cancel₀ _ H.radius_pos.ne']
  ring

lemma normalized (x : ℝ) :
    D.normedPoint x (D.branch F x)=D.cReal F (D.coord x) := by
  funext i
  rw [normedPoint,branch,root,realPoint,centerline,add_sub_cancel_left,
    mul_div_cancel_left₀ _ H.radius_pos.ne']

lemma compare_correction (hs : |s|≤1) (hu : ‖lift u‖≤1/2) :
    ‖u-D.cReal F s‖≤2*‖D.normalMap‖*‖F.real A.n (D.time s) (D.realPoint s u)‖ := by
  let U := lift u
  let T := D.correction F s
  let G := D.improve F s
  let r := F.real A.n (D.time s) (D.realPoint s u)
  have ht : ‖T‖≤1/2 := (H.small_correction (real_norm hs)).trans (by norm_num)
  have hc : dist (G U) (G T)≤1/2*dist U T := (H.tube.shrink (real_norm hs)).distance hu ht
  have he : G T=T := H.tube.eq (real_norm hs)
  have hv : G U=U-D.normalMap (lift r) := by
    rw [show G U=D.improve F s (lift u) from rfl,H.form,
      H.lifted hs (hu.trans (by norm_num))]
    rfl
  have hm := D.normalMap.le_opNorm (lift r)
  rw [lift_norm] at hm
  have hb := dist_triangle U (G U) T
  have hd : dist U (G U)=‖D.normalMap (lift r)‖ := by rw [hv,dist_eq_norm_sub,sub_sub_cancel]
  rw [hd] at hb
  rw [he] at hc
  rw [← lift_norm,lift_sub,← H.stays hs,← dist_eq_norm_sub]
  change dist U T≤2*‖D.normalMap‖*‖r‖
  linarith
end Tested
end Patch

end PL01.Family.TwoQuery.Slate
