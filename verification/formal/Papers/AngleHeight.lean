import Papers.AllOpt
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def Y (t x : ℝ) := √(L.mark t x/(1-L.mark t x))
variable {L}
namespace Join
variable (j : L.Join t)
include j

lemma mark_range (h : x∈Ico (L.rβ 0) (cut ℓ)) : L.mark t x∈Ico (0:ℝ) 1 := by
  have hx := Ico_subset_Icc_self h
  constructor
  · rw [← j.mark_before]
    exact j.strict.monotoneOn (left_mem_Icc.mpr j.lower.1.2.le) hx h.1
  rw [← j.mark_after]
  exact j.strict hx (right_mem_Icc.mpr j.lower.1.2.le) h.2

lemma y_cont : ContinuousOn (L.Y t) (Ico (L.rβ 0) (cut ℓ)) := by
  have c := j.cM.mono Ico_subset_Icc_self
  exact (c.div (continuousOn_const.sub c)
    (fun _ hx => (sub_pos.mpr (j.mark_range hx).2).ne')).sqrt

lemma y_strict : StrictMonoOn (L.Y t) (Ico (L.rβ 0) (cut ℓ)) := by
  intro x hx y hy h
  have v := j.mark_range hx
  have w' := j.mark_range hy
  apply Real.sqrt_lt_sqrt (div_nonneg v.1 (sub_nonneg.mpr v.2.le))
  rw [div_lt_div_iff₀ (sub_pos.mpr v.2) (sub_pos.mpr w'.2)]
  linarith only [j.strict (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) h]

omit j in
lemma recover (hy : 0≤y) (h : L.mark t x=squash (y^2)) : L.Y t x=y := by
  rw [Y,h,squash,show y^2/(1+y^2)/(1-y^2/(1+y^2))=y^2 by
    have e : 1-y^2/(1+y^2)=1/(1+y^2) := by field_simp;ring
    rw [e]
    field_simp,Real.sqrt_sq hy]

lemma y_all (hy : 0≤y) : ∃! x, x∈Ico (L.rβ 0) (cut ℓ) ∧ L.Y t x=y := by
  have h0 : squash (y^2)∈Ico (0:ℝ) 1 := by
    unfold squash
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have he : squash (y^2)∈Icc (L.mark t (L.rβ 0)) (L.mark t (cut ℓ)) := by
    rw [j.mark_before,j.mark_after]
    exact Ico_subset_Icc_self h0
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc j.lower.1.2.le j.cM he
  have h1 : x∈Ico (L.rβ 0) (cut ℓ) := by
    refine ⟨hx.1,hx.2.lt_of_ne ?_⟩
    intro h
    exact h0.2.ne (e.symm.trans ((congrArg (L.mark t) h).trans j.mark_after))
  have ey := recover hy e
  exact ⟨x,⟨h1,ey⟩,fun _ hz => j.y_strict.injOn hz.1 h1 (hz.2.trans ey.symm)⟩

lemma y_at_one (hx : x∈Ioo (L.rβ 0) (cut ℓ)) : L.Y t x=1 ↔ L.mark t x=1/2 := by
  have h : ∀ v, L.mark t v=1/2 → L.Y t v=1 :=
    fun v h => recover zero_le_one (by rw [h,squash];norm_num)
  refine ⟨fun e => ?_,h x⟩
  obtain ⟨v,⟨hv,he⟩,_⟩ := j.crest
  rw [j.y_strict.injOn (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hv)
    (e.trans (h _ he).symm),he]
end Join
end Frame
end PL01.Family.PG.Transfer
