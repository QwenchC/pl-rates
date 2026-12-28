import Papers.JoinLaws
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def rρ (z : ℝ) := L.d z*(L.diag z*L.rad z+z^2*L.G z)
variable {L}

lemma Spot.stop (D : L.Spot z) : 1-L.rρ z=L.α z*L.rL z := by
  have h := D.req
  have e := D.den_pos
  unfold Radial.eq at h
  unfold α rL rρ d
  field_simp
  unfold den
  linarith only [h]

lemma Spot.rho (D : L.Spot z) (hz : 0<z) : 0<L.rρ z ∧ L.rρ z≤1 := by
  have h1 := D.dp
  have h2 := D.hG
  have h3 := D.rad_nn
  have h4 := zero_lt_one.trans_le D.hA
  refine ⟨by unfold rρ;positivity,?_⟩
  exact sub_nonneg.mp (D.stop.symm ▸ mul_nonneg (mul_nonneg h1.le h3)
    (zero_lt_one.trans (D.rad_hi hz)).le)

variable (L) in
lemma rad_zero : 0<L.rad 0 :=
  L.join_zero.radial_root.pos (by simp [delta])

variable (L) in
lemma later : L.α 0=1-L.rβ 0 := by simp [α,rβ]
variable (L) in
lemma inverse_zero : (1-L.rβ 0)*L.rL 0=L.rβ 0 := by
  have h : L.rρ 0=L.α 0 := by simp [rρ,α,L.unit.1]
  have he := L.join_zero.stop
  rw [h,later] at he
  linarith only [he]

variable (L) in
lemma rad_zero_strict : 1<L.rL 0 := by
  rw [rL,L.unit.1]
  exact lt_add_of_pos_right _ (mul_pos L.join_zero.hJ L.rad_zero)

variable (L) in
lemma radial_zero :
    1/2<L.rβ 0 ∧ L.rβ 0<1 ∧ test p ℓ (L.rβ 0)=0 := by
  have h0 : 0<1-L.rβ 0 := L.later ▸ mul_pos L.join_zero.dp L.rad_zero
  have h1 : 1/2<L.rβ 0 := by
    linarith only [L.inverse_zero,mul_lt_mul_of_pos_left L.rad_zero_strict h0]
  refine ⟨h1,by linarith,?_⟩
  have h := L.inverse_zero
  rw [rL,L.unit.1,L.initial.2] at h
  have e := L.join_zero.d_eq
  rw [L.later] at e
  have he : 2*L.rβ 0-1=(1-L.rβ 0)*(2*p*L.rad 0) := by linarith only [h]
  unfold test
  rw [he,← e]
  have h' := L.later
  unfold α at h'
  linear_combination 2*p*(1-L.rβ 0)*h'

lemma Join.lower (j : L.Join t) :
    L.rβ 0∈Ioo (floorStep ℓ) (cut ℓ) ∧ test p ℓ (L.rβ 0)=0 := by
  obtain ⟨h1,h2,h3⟩ := L.radial_zero
  have he := j.radial_increasing (left_mem_Icc.mpr j.hz.le) (right_mem_Icc.mpr j.hz.le) j.hz
  have hv := j.line_decreasing (left_mem_Icc.mpr j.hz.le) (right_mem_Icc.mpr j.hz.le) j.hz
  rw [← j.β_eq,line_zero] at hv
  exact ⟨⟨lt_of_not_ge fun h => (negative_test L.hp L.gap h1.le h h2).ne h3,
    he.trans hv⟩,h3⟩

variable (L) in
lemma line_zero_amp : L.sL 0=1+p/(cut ℓ-ℓ) := by
  have h1 := sub_pos.mpr L.lt
  have h2 := Spot.op L 0
  rw [sL,L.unit.1,← L.line_zero,sβ]
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,sub_zero,add_sub_cancel_left]
  field_simp
end Frame
end PL01.Family.PG.Transfer
