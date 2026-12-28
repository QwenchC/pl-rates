import Papers.CairnAverage
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
variable {ι : Type} [Fintype ι] {P : ι → ℝ} {T : ι → Base}

lemma test_quad (h : ∀ t∈Ioc (0:ℝ) 1,0≤ t*x+t^2*y) : 0≤x := by
  have he : Tendsto (fun t : ℝ => x+t*y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t*y) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  apply ge_of_tendsto he
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  apply nonneg_of_mul_nonneg_right _ ht.1
  linarith only [h t ⟨ht.1,ht.2.le⟩]

lemma pair_min (P : ι → ℝ) (T : ι → Base) (q z : ι → ℝ) (hq : Prob q) (hz : Prob z)
    (hm : ∀ u,Prob u → avg q P+‖mix q T‖^2/2≤avg u P+‖mix u T‖^2/2) :
    avg q P+⟪mix q T,mix q T⟫≤avg z P+⟪mix z T,mix q T⟫ := by
  apply sub_nonneg.mp
  apply test_quad (y:=‖mix z T-mix q T‖^2/2)
  intro t ht
  let u := (1-t) • q+t • z
  have hu : Prob u := convex_stdSimplex ℝ ι hq hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _)
  have h₁ : avg u P=(1-t)*avg q P+t*avg z P := by
    simp only [u,avg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  have h₂ : mix u T=mix q T+t • (mix z T-mix q T) := by
    simp only [u,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
      sum_add_distrib,←Finset.smul_sum]
    module
  have h := hm _ hu
  rw [h₁,h₂,norm_add_sq_real,real_inner_smul_right,inner_sub_right,
    real_inner_comm (mix z T) (mix q T),norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  linarith only [h]

lemma support_exists [Nonempty ι] (P : ι → ℝ) (T : ι → Base) :
    ∃ q : ι → ℝ,Prob q ∧ ∀ i,
      avg q (fun j => P j+⟪T j,mix q T⟫)≤P i+⟪T i,mix q T⟫ := by
  classical
  let V (i : ι) (j : ι) : ℝ := if i=j then 1 else 0
  have hv (i) : Prob (V i) := by
    refine ⟨fun j => by unfold V;split <;> norm_num,by simp [V]⟩
  let f := fun q => avg q P+‖mix q T‖^2/2
  have hc : Continuous f := by unfold f avg mix;fun_prop
  obtain ⟨q,hq,hm⟩ := (isCompact_stdSimplex ℝ ι).exists_isMinOn
    ⟨_,hv (Classical.arbitrary ι)⟩ hc.continuousOn
  refine ⟨q,hq,fun i => ?_⟩
  have h := pair_min P T _ _ hq (hv i) (fun _ h => hm h)
  rw [avg_add,mix_inner]
  simpa [V,avg,mix,ite_smul] using h

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
