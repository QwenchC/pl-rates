import Papers.NoiseExtend
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {R : Ray}

def clip (A : Plan) : Ray :=
  ⟨A.fee+A.α,A.U,A.Xc,fun i => { A.row i with p := (A.row i).p+A.α }⟩
lemma clip_ok (F : Valid 1 A) : Short (clip A) := by
  refine ⟨add_nonneg F.cost F.extra,by simpa [clip] using F.disk,
    fun i hi => F.pos i hi.1,?_,?_,?_⟩
  · intro i hi
    have ht := F.goal i hi.1
    have h : (i:ℝ) ≤ 1 := by exact_mod_cast hi.2
    simp only [Target,clip] at ht ⊢
    have ha := F.extra
    linear_combination ht+A.α*h
  · intro i hi j hj
    have h := F.cross i hi.1 j hj.1
    simp only [Cross,clip] at h ⊢
    linarith only [h]
  intro j hj
  have h := F.far j hj.1
  have hp : 0<(j:ℝ) := by exact_mod_cast hj.1
  simp only [Cross,Ray.far,clip,Plan.far] at h ⊢
  linear_combination h+(j:ℝ)*F.extra

lemma scale_cost (F : Valid c A) (hc : 0<c) :
    ∃ D, Valid 1 D ∧ gain 1 D-D.fee-2*a*D.α=(gain c A-A.fee-2*a*A.α)/c := by
  have hv : (0:ℝ)^4≤(1/c)*A.T+0*A.T := by
    rw [zero_pow (by decide : (4:ℕ)≠0),zero_mul,add_zero]
    exact mul_nonneg (by positivity) F.t
  have hd := conic F F hc.le hc.le (by positivity : 0≤1/c) le_rfl le_rfl hv
  rw [zero_mul,add_zero,one_div,inv_mul_cancel₀ hc.ne'] at hd
  refine ⟨_,hd,?_⟩
  simp only [gain,mix]
  field_simp
  ring

theorem loss (F : Valid c A) (hc : 0≤c) :
    gain c A-A.fee-2*a*A.α ≤ c*slope := by
  rcases hc.eq_or_lt with h|h
  · have he := gain_le F hc
    have hx := mul_nonneg ap.le F.extra
    subst c
    linarith only [he,F.cost,hx]
  obtain ⟨D,G,he⟩ := scale_cost F h
  have ht := Short_le (clip_ok G)
  have hp : 1≤2*a := by nlinarith only [aa,ap]
  simp only [Ray.val,clip] at ht
  rw [mul_comm c,← div_le_iff₀ h,← he,gain]
  linarith only [ht,mul_le_mul_of_nonneg_right hp G.extra]

lemma slope_top : slope≤B := csSup_le ⟨_,_,short_sample,rfl⟩ (by
  rintro _ ⟨R,F,rfl⟩
  linarith only [F.gain,F.cost])

lemma slope_pos : 0< slope := by linarith only [slope_lo]

end PL01.Family.Coin.Noise
