import Papers.AngleHeight
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}
namespace Join
variable (j : L.Join t)
include j

lemma yr (hk : k=√((p-ℓ)/(1-p))) (hz : z∈Icc (0:ℝ) t) :
    L.Y t (L.rβ z)=z/k := by
  have hp := sub_pos.mpr L.hu
  have hg := sub_pos.mpr L.gap
  have h1 : 0<k := by rw [hk];positivity
  apply recover (div_nonneg hz.1 h1.le)
  rw [j.mr hz,yR,div_pow,hk,sq_sqrt (by positivity)]
  congr 1
  field_simp

lemma ys (hk : k=√((p-ℓ)/(1-p))) (hz : z∈Ioc (0:ℝ) t) :
    L.Y t (L.sβ z)=L.o z/(z*k) := by
  have hp := sub_pos.mpr L.hu
  have hg := sub_pos.mpr L.gap
  have h1 : 0<k := by rw [hk];positivity
  have hz' := hz.1
  apply recover (div_pos (Spot.o_pos L z) (mul_pos hz' h1)).le
  rw [j.ms hz,yS,div_pow,mul_pow,hk,sq_sqrt (by positivity)]
  congr 1
  field_simp

lemma find_straight (hk : k=√((p-ℓ)/(1-p))) (h : t<k) :
    ∃! z, z∈Ioo (0:ℝ) t ∧ L.o z=k*z := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := j.crest
  have ey := (j.y_at_one hx).mpr he
  have ht := j.yr hk (right_mem_Icc.mpr j.hz.le)
  have h1 : L.rβ t < x := by
    apply (j.y_strict.lt_iff_lt ⟨j.before.le,j.after⟩ (Ioo_subset_Ico_self hx)).mp
    rw [ht,ey]
    exact (div_lt_one (j.hz.trans h)).mpr h
  obtain ⟨z,hz,rfl⟩ := j.sr.onto _ ⟨h1.le,hx.2.le⟩
  have h0 : 0<z := hz.1.lt_of_ne (by
    intro e
    exact hx.2.ne ((congrArg L.sβ e.symm).trans L.line_zero))
  have h2 : z<t := hz.2.lt_of_ne (by intro e;rw [e,← j.β_eq] at h1;exact lt_irrefl _ h1)
  refine ⟨z,⟨⟨h0,h2⟩,(j.right_choice hk ⟨h0,hz.2⟩).mp he⟩,?_⟩
  rintro v ⟨hv,ev⟩
  have hs : L.sβ v∈Icc (L.rβ 0) (cut ℓ) :=
    Icc_subset_Icc_left j.before.le (j.s_range (Ioo_subset_Icc_self hv))
  exact j.sr.inj (Ioo_subset_Icc_self hv) hz
    (j.strict.injOn hs (Ioo_subset_Icc_self hx)
      (((j.right_choice hk (Ioo_subset_Ioc_self hv)).mpr ev).trans he.symm))

theorem unique_best : ∃! x, 0<x ∧ ∀ y, 0<y → y≠x → ∀ N : ℕ, 0<N →
    L.amp t x^(2*N)<L.amp t y^(2*N) := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := j.crest
  have hx0 : 0<x := by linarith [hx.1,L.radial_zero.1]
  refine ⟨x,⟨hx0,fun _ hy hne _ hn => j.best hx he hy hne hn⟩,fun y hy => ?_⟩
  by_contra h
  exact (j.best hx he hy.1 h (show 0<(1:ℕ) by decide)).not_ge
    (hy.2 x hx0 (Ne.symm h) 1 (by decide)).le
end Join
end Frame
end PL01.Family.PG.Transfer
