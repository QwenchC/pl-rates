import Papers.YarrowDistance
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
  {x y s t : ℝ} {u v : Point A} {W V : ℝ → Point A}

namespace Patch.Tested
variable (H : D.Tested F)
include H
lemma recover_bound (hx : D.interior x) (hv : ‖D.normedPoint x v‖≤1/2) :
    ‖v-D.branch F x‖≤D.factorBound*‖F.real A.n x v‖ := by
  have hd : v-D.branch F x=D.r • (D.normedPoint x v-D.cReal F (D.coord x)) := by
    funext i
    have he := congrFun (H.normed_eq x v) i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Patch.branch,Patch.root,Patch.realPoint] at he ⊢
    linarith
  have h := H.compare_correction (u:=D.normedPoint x v) (le_of_lt hx)
    (by rwa [lift_norm])
  rw [H.normed_eq,H.time_coord] at h
  rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos H.radius_pos,Patch.factorBound,mul_assoc]
  exact mul_le_mul_of_nonneg_left h H.radius_pos.le

lemma transfer_bound (hx : D.interior x) (hf : W =ᶠ[𝓝 x] D.branch F)
    (hv : ContinuousAt V x) (hh : V x=W x) :
    (fun t => V t-W t) =O[𝓝 x] (fun t => F.real A.n t (V t)) := by
  have h₀ : ContinuousAt (fun t => D.normedPoint t (V t)) x := by
    apply continuousAt_pi.mpr
    intro i
    exact ((continuousAt_pi.mp hv i).sub (D.center_cont i x)).div_const _
  have h₁ : ‖D.normedPoint x (V x)‖<1/2 := by
    rw [hh,hf.eq_of_nhds,H.normalized,← lift_norm]
    exact (H.near (le_of_lt hx)).trans_lt (by norm_num)
  apply IsBigO.of_bound D.factorBound
  filter_upwards [hx.near,hf,h₀.norm.eventually_lt continuousAt_const h₁] with t ht he hc
  rw [he]
  exact H.recover_bound ht hc.le
end Patch.Tested

lemma Follows.contact (H : Follows A F P W x)
    (hv : ContinuousAt V x) (hh : V x=W x)
    (he : HasDerivAt (fun t => F.real A.n t (V t)) 0 x) :
    HasDerivAt (fun t => V t-W t) 0 x := by
  have hz : F.real A.n x (V x)=0 := by rw [hh,H.satisfies]
  obtain ⟨D,hD,hx,hf⟩ := H
  have hd := he.isLittleO
  simp only [hz,smul_zero,sub_zero] at hd
  rw [hasDerivAt_iff_isLittleO]
  simp only [hh,sub_self,smul_zero,sub_zero]
  exact (hD.transfer_bound hx.nh hf hv hh).trans_isLittleO hd

end PL01.Family.TwoQuery.Slate
