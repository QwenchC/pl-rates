import Papers.GustBootstrap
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

def upperCost (N : ℝ) := 2*(pCost N)^2 + errorCost N*(1+pCost N)
def lowerCost (N : ℝ) := (pCost N)^2 + testCost N*(1+pCost N)
def moment (N : ℝ) := 2*(upperCost N+lowerCost N)

lemma upper_nn (hn : 0<N) : 0≤upperCost N := by
  have := p_pos hn
  have := err_pos hn
  unfold upperCost;positivity

lemma lower_nn (hn : 0<N) : 0≤lowerCost N := by
  have := p_pos hn
  have := test_pos hn
  unfold lowerCost;positivity

lemma moment_nn (hn : 0<N) : 0≤ moment N :=
  mul_nonneg (by norm_num) (add_nonneg (upper_nn hn) (lower_nn hn))

lemma split_controls (hu : 0≤u) (hv : 0≤v) (hx : x≤u) (hy : y≤u) (hl : -v≤x+a*y) :
    |x|≤2*(u+v) ∧ |y|≤2*(u+v) := by
  have he := mul_le_mul_of_nonneg_right au.le hu
  have ha := mul_le_mul_of_nonneg_left hy ap.le
  have hh := mul_le_mul_of_nonneg_right a_lower (add_nonneg hu hv)
  have h₁ : -(2*(u+v)) ≤ y := by
    apply le_of_mul_le_mul_left _ ap
    linarith only [hh,hx,hl]
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith only [ha,he,hl,hu,hv],by linarith only [hx,hu,hv]⟩,
    h₁,by linarith only [hy,hu,hv]⟩

variable (H : Control D N) (F : Seen D T N)
include H F

lemma scaled (h : 0≤x) :
    x*scale D.r ‖T.P‖ ≤ x*(1+pCost N)*D.r^2 := by
  unfold scale
  have hr := H.rn
  linear_combination x*D.r*p_growth H F

lemma move_cost : W/2*‖T.P‖^2+err N D.r ‖T.P‖ ≤ upperCost N*D.r^2 := by
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (p_growth H F) 2
  have hh := scaled H F (err_pos H.np)
  change _+errorCost N*scale _ _≤_
  unfold upperCost
  linarith only [h0,hh,sq_nonneg ‖T.P‖,mul_le_mul_of_nonneg_right Wu (sq_nonneg ‖T.P‖)]

lemma moments_P :
    |⟪D.mid,T.P⟫|≤ moment N*D.r^2 ∧ |⟪D.C,T.P⟫|≤ moment N*D.r^2 := by
  have hx := d_up H F
  have hy := c_up H F
  have hu := mul_nonneg (upper_nn H.np) (sq_nonneg D.r)
  have hv := mul_nonneg (lower_nn H.np) (sq_nonneg D.r)
  rw [moment, mul_assoc,add_mul]
  refine split_controls hu hv ?_ (hy.trans (move_cost H F)) ?_
  · linarith only [hx,move_cost H F,sq_nonneg ‖T.P‖,
      mul_nonneg wp.le (sq_nonneg ‖T.P‖)]
  have h := scaled H F (test_pos H.np)
  have hp := pow_le_pow_left₀ (norm_nonneg _) (p_growth H F) 2
  unfold lowerCost
  linarith only [h,hp,first_lower H F,sq_nonneg ‖T.P‖]

lemma shifted_fee :
    D.F.f (D.final T)-D.h ≤ 3*(upperCost N+moment N)*D.r^2 := by
  have h := output_shift H F
  have he : D.F.f (D.final T)-D.h ≤ W*((upperCost N+moment N)*D.r^2) := by
    have hp := (abs_le.mp (moments_P H F).2).1
    have hw := wp
    linear_combination h+W*move_cost H F+W*hp
  have hh := add_nonneg (upper_nn H.np) (moment_nn H.np)
  linear_combination he+(upperCost N+moment N)*D.r^2*Wu

end PL01.Family.Coin.Noise.Growth
