import Papers.ProfileRoot
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Profile
variable {p z v t c q x y r : ℝ} {Q Z : ℝ → ℝ}

def gain (Q : ℝ → ℝ) (p : ℝ) := 1-Q p/root p^4

lemma reference (hp : p∈Ioo (0:ℝ) 1) : rate p 0 (bestStep p 0)^2=root p^4 := by
  rw [(convex_best hp.1 hp.2 (root_eq (Ioo_subset_Ico_self hp))).2,← pow_mul]

/-- III (tq:gain), with q the negative of the derivative of Q. -/
theorem gain_identity (hp : p∈Ioo (0:ℝ) 1) (hQ : HasDerivAt Q (-q) p) :
    DifferentiableAt ℝ (gain Q) p ∧
    root p^4*_root_.deriv (gain Q) p=q-4*Q p*(1+root p^2)/((1-p)*(1+p*root p^2)) := by
  have hz := pos (Ioo_subset_Ico_self hp)
  have he := ((hQ.div ((Profile.deriv hp).fun_pow 4)
    (show root p^4≠0 by positivity)).const_sub 1)
  change HasDerivAt (gain Q) _ p at he
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv,velocity]
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  norm_num
  field_simp
  ring

lemma start :
    Tendsto (fun p => (root p^4-1)/p) (𝓝[>] (0:ℝ)) (𝓝 (-8:ℝ)) ∧
    Tendsto (fun p => root p^4) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)) := by
  obtain ⟨Z,hz,hd,hr⟩ := branch (p:=0) ⟨le_rfl,zero_lt_one⟩
  rw [root_zero] at hz
  have he : HasDerivAt (fun p => Z p^4) (-8) 0 := by
    convert! hd.fun_pow 4 using 1
    norm_num [hz,root_zero,velocity]
  have hh : ∀ᶠ p in 𝓝[>] (0:ℝ),root p=Z p := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one] with p h hp
    exact h hp
  constructor
  · apply he.tendsto_slope_zero_right.congr'
    filter_upwards [hh] with p h
    simp [h,smul_eq_mul,hz,div_eq_inv_mul]
  have ht := he.continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  simp only [hz,one_pow] at ht
  exact ht.congr' (hh.mono fun _ e => by rw [← e])

end PL01.Family.TwoQuery.Profile
