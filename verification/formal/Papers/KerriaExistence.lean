import Papers.ModeMin
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : Split E} {p ℓ β r : ℝ} {x y z : E}

namespace Split
variable (H : A.Data p ℓ)
include H

/-- Even with a constrained domain, one supporting plane to the regularizer
    suffices to bound every positive proximal subproblem from below. -/
lemma bounded (hx : x∈A.D) (h : 0<r) : BddBelow (A.ProxCost r x '' A.D) := by
  let t := |ℓ|+1
  have ht : 0≤ t := by unfold t;positivity
  have hu : 0<ℓ+t := by unfold t;linarith [neg_le_abs ℓ]
  obtain ⟨u,hD,hg⟩ := H.minimizer ht hu hx
  let w := t • (x-u)-A.f.g u
  have hw : A.Sub u w := H.sub_min hD ht hg
  refine ⟨A.r u+⟪w,x-u⟫-‖w+A.f.g x‖^2/(2*r),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hv := hw y hy
  rw [show y-u=(x-u)+(y-x) by abel,inner_add_right] at hv
  have hn := sq_nonneg ‖w+A.f.g x+r • (y-x)‖
  rw [norm_add_sq_real,real_inner_smul_right,inner_add_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos h,mul_pow] at hn
  unfold ProxCost
  field_simp
  linarith only [hn,mul_le_mul_of_nonneg_left hv h.le]

lemma pair_bound (hb : BddBelow (A.ProxCost r x '' A.D)) {u : E} (hu : u∈A.D) (hz : z∈A.D) :
    2*A.cost x r+r/4*‖z-u‖^2≤A.ProxCost r x u+A.ProxCost r x z := by
  let c := (1/2:ℝ)
  have h0 : 0≤c := by norm_num [c]
  have h1 : c+c=1 := by norm_num [c]
  let s := c • u+c • z
  have h := csInf_le hb (mem_image_of_mem (A.ProxCost r x) (H.cvx.1 hu hz h0 h0 h1))
  have hh := H.cvx.2 hu hz h0 h0 h1
  have e : 2*‖s-x‖^2+‖z-u‖^2/2 = ‖u-x‖^2+‖z-x‖^2 := by
    rw [show s-x = c • ((u-x)+(z-x)) by unfold s c;module,
      show z-u=z-x-(u-x) by abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,
      mul_pow,norm_add_sq_real,norm_sub_sq_real (z-x) (u-x),real_inner_comm (z-x) (u-x)]
    unfold c
    ring
  have v : 2*⟪A.f.g x,s-x⟫=⟪A.f.g x,u-x⟫+⟪A.f.g x,z-x⟫ := by
    rw [show s-x=c • ((u-x)+(z-x)) by unfold s c;module,
      real_inner_smul_right,inner_add_right]
    unfold c
    ring
  change A.cost x r ≤ A.ProxCost r x s at h
  change A.r s≤c*A.r u+c*A.r z at hh
  unfold ProxCost at h ⊢
  unfold c at hh
  linarith only [h,hh,v,congrArg (r*·) e]

lemma attained (hx : x∈A.D) (h : 0<r) : ∃ z, A.Update r x z := by
  have hb := bounded H hx h
  obtain ⟨a,_,ha,he⟩ := exists_seq_tendsto_sInf
    (Set.Nonempty.image (A.ProxCost r x) (show A.D.Nonempty from ⟨x,hx⟩)) hb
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
    have hm := pair_bound H hb (hu j) (hu i)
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
  exact ⟨z,hx,ht.1,fun _ hu => hz'.trans (csInf_le hb (mem_image_of_mem _ hu))⟩

theorem well_defined (hx : x∈A.D) (h : 0<β) : ∃! y,A.Update β x y := by
  obtain ⟨y,hy⟩ := attained H hx h
  refine ⟨y,hy,fun z hz => ?_⟩
  have hn := near hy H le_rfl hz
  rw [sub_self,zero_mul] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [nonpos_of_mul_nonpos_right hn h]))

end Split

end PL01.Family.PG
