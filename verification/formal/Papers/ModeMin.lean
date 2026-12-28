import Papers.ModeProx
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

namespace Split
variable (T : A.Update β x y) (H : A.Data p ℓ)
include T H

lemma exists_update (hr : β≤r) (h : 0<r) : ∃ z, A.Update r x z := by
  obtain ⟨a,_,ha,he⟩ := exists_seq_tendsto_sInf
    (Set.Nonempty.image (A.ProxCost r x) (show A.D.Nonempty from ⟨x,T.1⟩)) (bdd T hr)
  choose u hu heq using he
  change Tendsto a atTop (𝓝 (A.cost x r)) at ha
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (ha.eventually (gt_mem_nhds (show A.cost x r < A.cost x r+r/8*ε^2 by
        exact lt_add_of_pos_right _ (by positivity))))
    refine ⟨N,?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    by_contra! hle
    have hm := midpoint T H hr (hu j) (hu i)
    rw [heq,heq] at hm
    linarith only [hm,hN i hi,hN j hj,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hε.le hle 2) h.le]
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  let f (u : E) := ⟪A.f.g x,u-x⟫+r/2*‖u-x‖^2
  have hf : Continuous f := by unfold f;fun_prop
  have ht := H.closed.mem_of_tendsto (hz.prodMk_nhds
    (ha.sub ((hf.tendsto _).comp hz))) (Eventually.of_forall (fun n => by
      change u n ∈ A.D ∧ A.r (u n) ≤ a n-f (u n)
      refine ⟨hu n,?_⟩
      rw [← heq]
      unfold ProxCost f
      linarith))
  have hh : A.r z≤A.cost x r-f z := ht.2
  have hz' : A.ProxCost r x z≤A.cost x r := by
    unfold ProxCost
    unfold f at hh
    linarith only [hh]
  exact ⟨z,T.1,ht.1,fun _ hu => hz'.trans (cost_le T hr hu)⟩

lemma near (hr : β≤r) (U : A.Update r x z) :
    β*‖z-y‖^2≤(r-β)*‖y-x‖^2 := by
  have e := T.sub H.cvx z U.2.1
  have h : A.ProxCost r x z≤A.ProxCost r x y := U.2.2 T.2.1
  have he : ‖z-x‖^2=‖z-y‖^2+2*⟪y-x,z-y⟫+‖y-x‖^2 := by
    rw [show z-x=y-x+(z-y) by abel,norm_add_sq_real]
    ring
  rw [inner_sub_left,real_inner_smul_left,show x-y= -(y-x) by abel,inner_neg_left] at e
  have eg : ⟪A.f.g x,z-x⟫=⟪A.f.g x,y-x⟫+⟪A.f.g x,z-y⟫ := by
    rw [← inner_add_right,show y-x+(z-y)=z-x by abel]
  unfold ProxCost at h
  linarith only [h,e,eg,congrArg (β*·) he,mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖z-x‖)]
end Split
end PL01.Family.PG
