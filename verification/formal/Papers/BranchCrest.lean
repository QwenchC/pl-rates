import Papers.BranchAngle
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}
namespace Join
variable (j : L.Join t)
include j

lemma mr (hz : z∈Icc (0:ℝ) t) : L.mark t (L.rβ z)=squash (yR p ℓ z) :=
  j.l_eval hz
lemma ms (hz : z∈Ioc (0:ℝ) t) : L.mark t (L.sβ z)=squash (L.yS z) :=
  (j.r_eval j.m_eq (Ioc_subset_Icc_self hz)).trans (L.s_chart hz.1)

lemma mark_before : L.mark t (L.rβ 0)=0 := by
  rw [j.mr (left_mem_Icc.mpr j.hz.le)]
  simp [squash,yR]
lemma mark_after : L.mark t (cut ℓ)=1 := by
  rw [← L.line_zero,mark,j.r_eval j.m_eq (left_mem_Icc.mpr j.hz.le),L.s_start]

lemma strict : StrictMonoOn (L.mark t) (Icc (L.rβ 0) (cut ℓ)) := by
  rw [← Icc_union_Icc_eq_Icc j.before.le j.after.le]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc j.before.le) (isLeast_Icc j.after.le)
  · intro x hx y hy h
    obtain ⟨z,hz,rfl⟩ := j.rr.onto x hx
    obtain ⟨v,hv,rfl⟩ := j.rr.onto y hy
    rw [mark,j.l_eval hz,j.l_eval hv]
    exact L.r_rise hz.1 hv.1 ((j.radial_increasing.lt_iff_lt hz hv).mp h)
  intro x hx y hy h
  obtain ⟨z,hz,rfl⟩ := j.sr.onto x hx
  obtain ⟨v,hv,rfl⟩ := j.sr.onto y hy
  rw [mark,j.r_eval j.m_eq hz,j.r_eval j.m_eq hv]
  exact j.s_fall hv hz ((j.line_decreasing.lt_iff_gt hz hv).mp h)

lemma crest : ∃! x, x∈Ioo (L.rβ 0) (cut ℓ) ∧ L.mark t x=1/2 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (j.before.trans j.after).le j.cM
    (show (1:ℝ)/2 ∈ Icc (L.mark t (L.rβ 0)) (L.mark t (cut ℓ)) by
      rw [j.mark_before,j.mark_after];constructor <;> norm_num)
  refine ⟨x,⟨⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩,
    fun _ hv => j.strict.injOn (Ioo_subset_Icc_self hv.1) hx (hv.2.trans he.symm)⟩
  · rintro rfl;linarith [j.mark_before]
  intro h
  rw [h] at he
  linarith [j.mark_after]

lemma left_choice (hk : k=√((p-ℓ)/(1-p))) (h : k≤t) : L.mark t (L.rβ k)=1/2 := by
  have hp := sub_pos.mpr L.hu
  have hg := sub_pos.mpr L.gap
  have h0 : 0≤k := hk.symm ▸ sqrt_nonneg _
  have h1 : yR p ℓ k=1 := by
    rw [yR,hk,sq_sqrt (by positivity)]
    field_simp
  rw [j.mr ⟨h0,h⟩,h1,squash];norm_num

lemma right_choice (hk : k=√((p-ℓ)/(1-p))) (hz : z∈Ioc (0:ℝ) t) :
    L.mark t (L.sβ z)=1/2 ↔ L.o z=k*z := by
  have hp := sub_pos.mpr L.hu
  have hg := sub_pos.mpr L.gap
  have hz' := hz.1
  have h0 := L.ys_pos hz'
  have h1 : 0<k := by rw [hk];positivity
  rw [j.ms hz,squash,div_eq_div_iff (by positivity) (by norm_num),
    ← sq_eq_sq₀ (Spot.o_pos L z).le (mul_pos h1 hz').le,mul_pow,hk,sq_sqrt (by positivity)]
  unfold yS
  field_simp
  constructor <;> intro e <;> linarith only [e]
end Join
end Frame
end PL01.Family.PG.Transfer
