import Papers.GustScale
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

lemma read_space (H : Control D N) (ha : ‖D.A‖≤N) : ‖D.gen‖≤2*N := by
  apply (norm_add_le _ _).trans
  have e := mul_le_of_le_one_right H.np.le (H.rs.trans H.ru)
  linarith only [ha,H.e,e]

lemma Query.field (F : Query D N t j f) (H : Control D N) (ha : ‖D.A‖≤N) :
    ‖negGrad D.F (t • (D.y+j))‖≤6*N := by
  have hy : ‖D.y‖≤4*N := by
    rw [Ref.y,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [ap] : 0<1+a)]
    have h := read_space H ha
    linarith only [h,mul_le_mul_of_nonneg_right au.le (norm_nonneg D.gen)]
  have hj := F.mv.trans (mul_le_of_le_one_right H.np.le H.ru)
  have hx := neg_lip D.F (t • (D.y+j)) 0
  rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos F.time] at hx
  have hb := mul_le_of_le_one_left (norm_nonneg (D.y+j)) F.cap
  have hh := norm_add_le (negGrad D.F (t • (D.y+j))-D.A) D.A
  rw [sub_add_cancel] at hh
  change ‖negGrad D.F (t • (D.y+j))-D.A‖≤_ at hx
  linarith only [hy,hj,norm_add_le D.y j,hx,hb,hh,ha]

lemma Query.shift (F : Query D N t j f) (H : Control D N) :
    ‖(1+a) • D.e+j‖≤buffer N*D.r := by
  have h := norm_add_le ((1+a) • D.e) j
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [ap] : 0<1+a)] at h
  have he := H.e.trans (mul_le_mul_of_nonneg_left H.rs H.np.le)
  have h3 : 3*N≤buffer N := by unfold buffer;nlinarith only [H.big]
  linarith only [h,mul_le_mul_of_nonneg_right au.le (norm_nonneg D.e),he,F.mv,
    mul_le_mul_of_nonneg_right h3 H.rn]

lemma Query.error (F : Query D N t j f) (H : Control D N) (ha : ‖D.A‖≤N) :
    ‖t⁻¹ • (f-(1-t) • D.e)-D.f‖≤buffer N*D.r^2 := by
  have hp := F.time
  have hn := H.np
  have ht : t⁻¹≤N := (inv_le_iff_one_le_mul₀ hp).mpr F.inv
  have hh := F.err.trans (mul_le_mul_of_nonneg_left (F.field H ha) (sq_nonneg _))
  have h₁ : ‖f-(1-t) • D.e‖≤7*N*D.r^2 := by
    have hi := norm_sub_le f ((1-t) • D.e)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr F.cap)] at hi
    linarith only [hi,hh,H.e,mul_nonneg hp.le (norm_nonneg D.e)]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  have h₂ := mul_le_mul ht h₁ (norm_nonneg _) hn.le
  have h₃ : 7*N^2+N≤buffer N := by unfold buffer;nlinarith only [H.big]
  linarith only [h₂,H.f,mul_le_mul_of_nonneg_right h₃ (sq_nonneg D.r)]

theorem Query.seen (F : Query D N t j f) (H : Control D N) (ha : ‖D.A‖≤N)
    (hm : Minor D.F D.h R) (h₀ : ⟪R,D.gen⟫=0) (h₁ : ⟪R,reply D t j f⟫=0) :
    Seen D (view D t j f R) (buffer N) := by
  refine ⟨F.time,F.cap,F.inv.trans (mul_le_mul_of_nonneg_right (buffer_ge H.big) F.time.le),
    F.shift H,F.error H ha,?_,?_,?_,?_⟩
  · rw [site_eq];exact point_eq F.time D j
  · simpa only [view,add_sub_cancel] using hm
  · simpa only [view,add_sub_cancel] using h₀
  rw [reply_eq,real_inner_smul_right,inner_sub_right,real_inner_smul_right]
  simp only [view,add_sub_cancel,h₀,h₁,mul_zero,sub_zero]

end PL01.Family.Coin.Noise.Growth
