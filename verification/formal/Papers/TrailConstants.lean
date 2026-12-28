import Papers.TrailLower
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds
def a₀ : ℝ := √(1/2)
def root3 (x : ℝ) := x^(1/3:ℝ)
def K₂ : ℝ := root3 (2*W a₀^2)
def K₃ : ℝ := root3 (4*W a₀/a₀)
def C₂ := 3*W a₀*K₂^2
def C₃ := 3/2*a₀*W a₀^2*K₃^2
def eta (p : ℝ) := root3 (p/(1-p))
lemma cube {x : ℝ} (h : 0 ≤ x) : root3 x^3=x := by
  rw [root3,←Real.rpow_mul_natCast h]
  norm_num
lemma a_pos : 0<a₀ := sqrt_pos.mpr (by norm_num)
lemma W_pos : 0<W a₀ := by unfold W; linarith only [a_pos]
lemma a_sq : a₀^2=1/2 := sq_sqrt (by norm_num)
lemma k₂pos : 0<K₂ := Real.rpow_pos_of_pos (mul_pos (by norm_num) (sq_pos_of_pos W_pos)) _
lemma k₃pos : 0<K₃ :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) W_pos) a_pos) _
lemma k₂cube : K₂^3=2*W a₀^2 := cube (by positivity)
lemma k₃cube : K₃^3=4*W a₀/a₀ := cube (div_nonneg (mul_nonneg (by norm_num) W_pos.le) a_pos.le)
lemma C₂pos : 0<C₂ := mul_pos (mul_pos (by norm_num) W_pos) (sq_pos_of_pos k₂pos)
lemma C₃pos : 0<C₃ :=
  mul_pos (mul_pos (mul_pos (by norm_num) a_pos) (sq_pos_of_pos W_pos)) (sq_pos_of_pos k₃pos)

structure Band (p η : ℝ) : Prop where
  hp : 0<p
  lt : p<1
  pos : 0<η
  small : η ≤ 1/6000
  rep : p=η^3/(1+η^3)
  eq : η^3=p/(1-p)
  base : p ≤ η^3
  cost : p^(5/3:ℝ) ≤ η^5

variable {p : ℝ}
lemma band (hp : 0<p) (hs : p ≤ 1/216000000001) : Band p (eta p) := by
  have hl : p<1 := by linarith only [hs]
  have hu := sub_pos.mpr hl
  have he : 0<eta p := Real.rpow_pos_of_pos (div_pos hp hu) _
  have hc : eta p^3=p/(1-p) := cube (by positivity)
  have hb : p ≤ eta p^3 := by
    rw [hc,le_div_iff₀ hu]
    linarith only [sq_nonneg p]
  refine ⟨hp,hl,he,?_,?_,hc,hb,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by norm_num)
    rw [hc,div_le_iff₀ hu]
    linarith only [hs]
  · rw [hc,eq_div_iff (by positivity : (1:ℝ)+p/(1-p)≠0)]
    field_simp
    ring
  · apply (Real.rpow_le_rpow hp.le hb (by norm_num : (0:ℝ)≤5/3)).trans
    rw [←Real.rpow_natCast_mul he.le]
    norm_num

lemma band_fine (hp : 0<p) (hs : p ≤ 1/1000000000000) : eta p ≤ 1/9999 := by
  have h := band hp (by linarith only [hs])
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by norm_num)
  rw [h.eq,div_le_iff₀ (sub_pos.mpr h.lt)]
  linarith only [hs]

end PL01.Family.Coin.Trails
