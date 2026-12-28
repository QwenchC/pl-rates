import Papers.RillEscape
import Papers.NoiseCompare
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
variable {q : ℝ}
open Micro

def unit (p ε : ℝ) := p^(5/3:ℝ)+p*ε
def pass (p ε : ℝ) := p^(5/3:ℝ)*H (ε/p^(2/3:ℝ))
lemma Hnn (hx : 0≤x) : 0≤H x :=
  (add_nonneg (show 0≤C by unfold C;have := lp;have := rpos;positivity)
    (mul_nonneg hx slope_pos.le)).trans (lower hx)

lemma perspective (hx : 0<x) (hy : x≤y) (he : 0≤ε) :
    x*H (ε/x)≤y*H (ε/y) := by
  have hp := hx.trans_le hy
  have hs : 0≤1-x/y := sub_nonneg.mpr ((div_le_one hp).mpr hy)
  have h₀ := concave.2 (show ε/x∈Ici (0:ℝ) from div_nonneg he hx.le)
    (show (0:ℝ)∈Ici (0:ℝ) from mem_Ici.mpr le_rfl) (div_nonneg hx.le hp.le) hs (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_zero,add_zero] at h₀
  rw [show x/y*(ε/x)=ε/y by field_simp] at h₀
  have hv := (le_add_of_nonneg_right (mul_nonneg hs (Hnn le_rfl))).trans h₀
  rwa [←mul_div_right_comm,div_le_iff₀' hp] at hv

lemma split_power (hp : 0<p) : p^(5/3:ℝ)=p*p^(2/3:ℝ) := by
  rw [show (5/3:ℝ)=1+2/3 by norm_num,Real.rpow_add hp,Real.rpow_one]

lemma price_cap (hp : 0<p) (he : 0≤ε) : pass p ε≤(B+C)*unit p ε := by
  have hh := H_le (show 0≤ε/p^(2/3:ℝ) by positivity)
  have hb : 0≤B := (add_pos mpos len).le
  have hc : 0≤C := by unfold C;have := lp;have := rpos;positivity
  rw [pass,unit,split_power hp]
  have hz := mul_le_mul_of_nonneg_left hh (show 0≤p*p^(2/3:ℝ) by positivity)
  rw [mul_add,←mul_assoc _ _ B, mul_assoc p (p^(2/3:ℝ)) (ε/_),mul_div_cancel₀ _
    (ne_of_gt (by positivity))] at hz
  linarith only [hz,mul_nonneg hb (show 0≤p*p^(2/3:ℝ) by positivity),
    mul_nonneg hc (mul_nonneg hp.le he)]

variable (H₀ : Trails.Band p η)
include H₀
lemma close_param : p=ratio η := by
  rw [ratio,mul_pow,sq_sqrt H₀.pos.le,←pow_succ]
  exact H₀.rep
lemma step_param : η^3=p*(1+η^3) := (eq_div_iff (by have := H₀.pos; positivity)).mp H₀.rep |>.symm
lemma param_up : p≤η^3 := by linarith only [step_param H₀,mul_nonneg H₀.hp.le (pow_nonneg H₀.pos.le 3)]
lemma param_power : p^(2/3:ℝ)≤η^2 ∧ η^2≤(1+η^3)*p^(2/3:ℝ) := by
  have hp := H₀.hp
  have he := H₀.pos
  have hx : η^2=(η^3)^(2/3:ℝ) := by
    rw [←Real.rpow_natCast_mul he.le];norm_num
  constructor
  · rw [hx]
    exact Real.rpow_le_rpow hp.le (param_up H₀) (by norm_num)
  conv_lhs => rw [hx,step_param H₀,Real.mul_rpow hp.le (by positivity),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (by positivity)) (by norm_num)

lemma game_eq : V p ε=1-η^3*game η ε := by
  have h := H₀.pos
  rw [game,← close_param H₀,mul_pow,sq_sqrt h.le,←pow_succ,mul_div_cancel₀ _ (by positivity)]
  ring

end PL01.Family.Coin.Noise.OracleGame
