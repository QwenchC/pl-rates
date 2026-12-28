import Family.Convex
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Profile
variable {p z v t c q x y r : ℝ} {Q Z : ℝ → ℝ}

/-- The comparison function in III §9. Its value at p=0 is fixed by continuity. -/
def root (p : ℝ) := if h : p∈Ioo (0:ℝ) 1 then (convex_optimum_exists h.1 h.2).choose else 1
def back (z : ℝ) := (π/4-arctan z)/(π/4-arctan z+z)
def velocity (p z : ℝ) := -(z*(1+z^2))/((1-p)*(1+p*z^2))

lemma root_zero : root 0=1 := by simp [root]
lemma root_eq (hp : p∈Ico (0:ℝ) 1) :
    arctan (root p)+p/(1-p)*root p=π/4 := by
  rcases hp.1.eq_or_lt with e|e
  · subst p;simp [root_zero,arctan_one]
  rw [root,dite_eq_left (show p∈Ioo (0:ℝ) 1 from ⟨e,hp.2⟩)]
  exact (convex_optimum_exists e hp.2).choose_spec.1

lemma pos (hp : p∈Ico (0:ℝ) 1) : 0<root p := by
  by_contra! h
  have H := arctan_strictMono.monotone h
  have e := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp.1 (sub_nonneg.mpr hp.2.le)) h
  rw [arctan_zero] at H
  linarith only [root_eq hp,H,e,pi_pos]

lemma unique (hp : p∈Ioo (0:ℝ) 1) (h : back z=p) : root p=z := by
  have hd : π/4-arctan z+z≠0 := by
    intro e
    rw [back,e,div_zero] at h
    exact hp.1.ne h
  have he := (div_eq_iff hd).mp h
  apply (convex_optimum_exists hp.1 hp.2).unique (root_eq (Ioo_subset_Ico_self hp))
  have hx := sub_pos.mpr hp.2
  rw [div_mul_eq_mul_div,← eq_sub_iff_add_eq',div_eq_iff hx.ne']
  linarith only [he]

lemma inverse_at (hp : p∈Ico (0:ℝ) 1) :
    back (root p)=p ∧ HasStrictDerivAt back (velocity p (root p))⁻¹ (root p) := by
  have hz := pos hp
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  have he : π/4-arctan (root p)=p/(1-p)*root p := by linarith only [root_eq hp]
  have hd : 0<π/4-arctan (root p)+root p := by rw [he];positivity
  have hl : π/4-arctan (root p)+root p=root p/(1-p) := by rw [he];field_simp;ring
  constructor
  · rw [back,hl,he]
    field_simp
  have hf := (hasStrictDerivAt_arctan (root p)).const_sub (π/4)
  convert! hf.div (hf.add (hasStrictDerivAt_id (root p))) hd.ne' using 1
  simp only [Pi.add_apply,id_eq]
  rw [hl,he,velocity]
  field_simp
  ring

lemma branch (hp : p∈Ico (0:ℝ) 1) :
    ∃ Z : ℝ → ℝ, Z p=root p ∧ HasDerivAt Z (velocity p (root p)) p ∧
      ∀ᶠ y in 𝓝 p, y∈Ioo (0:ℝ) 1 → root y=Z y := by
  obtain ⟨he,hd⟩ := inverse_at hp
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  have hz := pos hp
  have hn : (velocity p (root p))⁻¹≠0 := by
    unfold velocity
    exact inv_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))
  have ht := (hd.to_localInverse hn).hasDerivAt
  have hl := (hd.eventually_left_inverse hn).self_of_nhds
  have hr := hd.eventually_right_inverse hn
  rw [inv_inv,he] at ht
  rw [he] at hl hr
  exact ⟨_,hl,ht,hr.mono fun _ e h => unique h e⟩

lemma deriv (hp : p∈Ioo (0:ℝ) 1) : HasDerivAt root (velocity p (root p)) p := by
  obtain ⟨Z,_,hd,hz⟩ := branch (Ioo_subset_Ico_self hp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hz,Ioo_mem_nhds hp.1 hp.2] with y h hy
  exact h hy

end PL01.Family.TwoQuery.Profile
