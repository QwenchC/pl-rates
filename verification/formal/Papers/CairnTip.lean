import Papers.CairnDrive
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
variable {G : Aim D}
namespace Speed
variable (T : Speed G)

def fast (s H x : ℝ) :=
  2*H^2*(2*T.gain+T.gain^2*s^2)-8*H/T.gain*(1+T.gain*s^2)*(T.size/X^2-T.push/2)+
    4*s^2/T.gain^2*‖T.drive x‖^2
def tip (s H x : ℝ) := (2*H) • T.axis s-(2*s^2/T.gain) • T.drive x

lemma tip_eq (hs : 0< s) (H x : ℝ) : Trails.tipVel (s^3) (T.gain*s^2) H (T.axis s)
    (s • T.drive x)=T.tip s H x := by
  rw [Trails.tipVel,smul_smul,show 2*s^3/(T.gain*s^2)*s=2*s^2/T.gain by
    have := T.gain_pos;field_simp];rfl

lemma tip_norm (s H x : ℝ) :
    ‖T.tip s H x‖^2=2*H^2+s^2*T.fast s H x := by
  rw [tip,axis,norm_sub_sq_real,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [mul_pow,sq_abs,pole_sq,real_inner_smul_left,real_inner_smul_right,T.speed_law,fast]
  ring

lemma fast_zero (x : ℝ) {H : ℝ} (he : H∈Icc (1/2:ℝ) 1) : T.fast 0 H x<0 := by
  have hp : 0<H := (by norm_num : (0:ℝ)<1/2).trans_le he.1
  have hg := T.gain_pos
  have hx := T.less
  rw [fast]
  simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,zero_div,zero_mul,mul_one]
  field_simp
  rw [mul_zero,mul_div_assoc 2 T.size]
  apply mul_neg_of_pos_of_neg hp
  linarith only [hx,mul_le_mul_of_nonneg_right he.2 (sq_nonneg T.gain)]

lemma head_pos (x : ℝ) {H : ℝ} (he : H∈Icc (1/2:ℝ) 1) :
    0<⟪e₀,T.tip 0 H x⟫ := by
  have hp : 0<H := (by norm_num : (0:ℝ)<1/2).trans_le he.1
  simp only [tip,axis,zero_pow (by decide : 2≠0),mul_zero,zero_div,zero_smul,
    sub_zero,add_zero,one_smul,real_inner_smul_right,pole,e₀_quad]
  have := xp
  positivity

lemma slow (hs : T.gain*s^2≤1) {H : ℝ} (he : H∈Icc (1/2:ℝ) 1) :
    (1-T.gain*s^2)^2*‖(2*H) • T.axis s‖^2≤2*H := by
  have hp : 0<H := (by norm_num : (0:ℝ)<1/2).trans_le he.1
  have hg := T.gain_pos
  have h : ((1-T.gain*s^2)*(1+T.gain*s^2))^2≤1 :=
    pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hs) (by positivity))
      (by linarith only [sq_nonneg (T.gain*s^2)])
  rw [axis,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,pole_sq]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg H),mul_le_mul_of_nonneg_left he.2 hp.le]
end Speed

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
