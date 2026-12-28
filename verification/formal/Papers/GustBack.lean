import Papers.GustDifference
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

def cCost (N : ℝ) :=
  N+(18+37*N)*(1+qCost N)+aCost N+2*bCost N+(qCost N)^2

lemma c_nn (hn : 0<N) : 0≤cCost N := by
  have := b_pos hn
  have := q_pos hn
  unfold cCost aCost
  positivity
variable (H : Control D N) (F : Seen D T N)
include H F

lemma output_slack :
    ⟪D.C,T.Q⟫ ≤ ⟪D.B,T.Q⟫+D.tail-‖T.Q‖^2/2 := by
  have hx := F.extra.gap_nn D.x
  have he := F.ca
  rw [inner_add_left,H.ca,zero_add] at he
  rw [change_gap,tip,inner_sub_right,inner_add_right,
    show negGrad D.F D.x=D.B from rfl,Ref.x,real_inner_smul_right,he,mul_zero,
    real_inner_comm D.B T.Q,real_inner_comm D.C T.Q] at hx
  unfold Ref.tail Ref.x
  linarith only [hx]

lemma moveQ : ‖D.z‖^2-‖D.z+a • T.Q‖^2≤(18+37*N)*scale D.r ‖T.Q‖ := by
  have hd : D.debt (D.C+T.Q)≤D.debt D.C+3*N*‖T.Q‖ := by
    have ht := (real_inner_le_norm T.Q (tip D.F D.y-D.C)).trans
      (mul_le_mul_of_nonneg_left H.ct (norm_nonneg _))
    have ha := ap
    unfold Ref.debt
    rw [change_gap]
    linarith only [mul_le_mul_of_nonneg_left ht ha.le,
      mul_le_mul_of_nonneg_right au.le (mul_nonneg H.np.le (norm_nonneg T.Q)),
      mul_nonneg H.np.le (norm_nonneg T.Q),mul_nonneg ha.le (sq_nonneg ‖T.Q‖)]
  have hh := H.bound (norm_nonneg _) (tested_C F.extra) hd
  rw [smul_add,← add_assoc] at hh
  exact hh

lemma qdot : |⟪D.C,T.Q⟫|≤cCost N*D.r^2 := by
  have hn := H.np
  have hr := H.rn
  have hq := q_pos hn
  have hb := b_pos hn
  have h₀ := (abs_le.mp (aq H F)).2
  have h₁ := (abs_le.mp (bq H F)).2
  have hp := pow_le_pow_left₀ (norm_nonneg _) (q_growth H F) 2
  have hs : scale D.r ‖T.Q‖≤(1+qCost N)*D.r^2 := by
    unfold scale
    linear_combination D.r*q_growth H F
  have he := moveQ H F
  have hz : ⟪D.z,T.Q⟫ = a*⟪D.A,T.Q⟫+⟪D.B,T.Q⟫+a*⟪D.C,T.Q⟫ := by
    rw [Ref.z,Ref.mid,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos ap,mul_pow,aa,real_inner_smul_right,hz] at he
  have hh : -⟪D.C,T.Q⟫≤(18+37*N)*scale D.r ‖T.Q‖+⟪D.A,T.Q⟫+2*a*⟪D.B,T.Q⟫+‖T.Q‖^2/2 := by
    linear_combination he+2*(⟪D.A,T.Q⟫+⟪D.C,T.Q⟫)*aa
  rw [abs_le,cCost]
  constructor
  · have ha := ap
    have hh' := mul_le_mul_of_nonneg_right au.le (mul_nonneg hb (sq_nonneg D.r))
    linarith only [hh,h₀,mul_le_mul_of_nonneg_left h₁ ha.le,hh',hp,sq_nonneg ‖T.Q‖,
      mul_nonneg hn.le (sq_nonneg D.r),mul_le_mul_of_nonneg_left hs
        (show 0≤18+37*N by positivity)]
  have he' : 0≤(18+37*N)*(1+qCost N)+aCost N+bCost N+(qCost N)^2 := by
    unfold aCost;positivity
  linarith only [output_slack H F,H.last,h₁,sq_nonneg ‖T.Q‖,mul_nonneg he' (sq_nonneg D.r)]

end PL01.Family.Coin.Noise.Growth
