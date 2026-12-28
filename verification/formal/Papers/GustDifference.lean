import Papers.GustMoments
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

def qCost (N : ℝ) := √(6*(upperCost N+moment N))+W*(pCost N+N)+N
def aCost (N : ℝ) := N*qCost N
def bCost (N : ℝ) := moment N+N^2+qCost N*(pCost N+2*N)

lemma q_pos (hn : 0<N) : 0≤qCost N := by
  have := p_pos hn
  have := wp
  unfold qCost;positivity

lemma b_pos (hn : 0<N) : 0≤bCost N := by
  have := p_pos hn
  have := q_pos hn
  have := moment_nn hn
  unfold bCost;positivity

variable (H : Control D N) (F : Seen D T N)
include H F

lemma q_growth : ‖T.Q‖≤qCost N*D.r := by
  have hs := H.rn
  have hx : ‖D.C+T.Q-negGrad D.F (D.final T)‖≤√(6*(upperCost N+moment N))*D.r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (mul_nonneg (by norm_num) (add_nonneg (upper_nn H.np) (moment_nn H.np)))]
    linarith only [F.extra.close F.perp,shifted_fee H F]
  have ho : ‖negGrad D.F (D.final T)-negGrad D.F D.out‖ ≤ W*((pCost N+N)*D.r) := by
    apply (neg_lip D.F _ _).trans
    rw [Ref.final,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos wp]
    apply mul_le_mul_of_nonneg_left _ wp.le
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p_growth H F) (F.read' H))
  have hh := norm_sub_le (D.C+T.Q-negGrad D.F D.out) (D.C-negGrad D.F D.out)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at hh
  have hz := norm_add_le (D.C+T.Q-negGrad D.F (D.final T)) (negGrad D.F (D.final T)-negGrad D.F D.out)
  rw [sub_add_sub_cancel] at hz
  unfold qCost
  linarith only [hh,hz,H.near,ho,hx]

lemma aq_eq : ⟪D.A,T.Q⟫= -⟪T.Q,D.e⟫ := by
  have he := F.ca
  rw [inner_add_left,H.ca,zero_add,Ref.gen,inner_add_right,real_inner_comm D.A T.Q] at he
  exact eq_neg_of_add_eq_zero_left he

lemma bq_eq : ⟪D.B,T.Q⟫= -⟪D.C,T.P⟫-⟪T.Q,T.P⟫-⟪D.C,T.b⟫-⟪T.Q,D.f+T.b⟫ := by
  have he := F.cb
  rw [inner_add_left,inner_add_right,H.cb,zero_add,inner_add_right,inner_add_right,
    Ref.readB,inner_add_right,inner_add_right,real_inner_comm D.B T.Q] at he
  rw [inner_add_right]
  linarith only [he]

lemma aq : |⟪D.A,T.Q⟫|≤aCost N*D.r^2 := by
  rw [aq_eq H F,abs_neg]
  have hr := H.rn
  have hq := q_pos H.np
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul (q_growth H F) (H.e.trans (mul_le_mul_of_nonneg_left H.rs H.np.le))
    (norm_nonneg _) (by positivity)).trans
  unfold aCost
  exact le_of_eq (by ring)

lemma bq : |⟪D.B,T.Q⟫|≤bCost N*D.r^2 := by
  have hn := H.np
  have hr := H.rn
  have hq := q_pos hn
  have h₁ := (abs_real_inner_le_norm T.Q T.P).trans
    (mul_le_mul (q_growth H F) (p_growth H F) (norm_nonneg _) (by positivity))
  have h₂ := (abs_real_inner_le_norm D.C T.b).trans
    (mul_le_mul H.normC F.read (norm_nonneg _) hn.le)
  have hh : ‖D.f+T.b‖≤2*N*D.r := by
    linarith only [norm_add_le D.f T.b,F.read' H,H.f.trans (mul_le_mul_of_nonneg_left H.rs hn.le)]
  have h₃ := (abs_real_inner_le_norm T.Q (D.f+T.b)).trans
    (mul_le_mul (q_growth H F) hh (norm_nonneg _) (by positivity))
  have h₀ := (moments_P H F).2
  rw [abs_le] at h₀ h₁ h₂ h₃
  rw [abs_le,bCost]
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,bq_eq H F]

end PL01.Family.Coin.Noise.Growth
