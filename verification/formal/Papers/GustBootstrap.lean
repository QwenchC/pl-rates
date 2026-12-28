import Papers.GustOutput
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

def testCost (N : ℝ) := 2*N*(18+37*N)
def errorCost (N : ℝ) := 5*N+4*N^2
def pCost (N : ℝ) := 1+2*(16*(testCost N+2*errorCost N))

lemma test_pos (hn : 0<N) : 0≤ testCost N := by unfold testCost;positivity
lemma err_pos (hn : 0<N) : 0≤errorCost N := by unfold errorCost;positivity
lemma p_pos (hn : 0<N) : 0≤pCost N := by
  have := test_pos hn
  have := err_pos hn
  unfold pCost
  positivity

lemma absorb (hn : 0≤N) (hr : 0≤r) (hp : 0≤p) (hh : p^2≤N*scale r p) :
    p≤(1+2*N)*r := by
  rw [scale] at hh
  rcases le_or_gt p r with h|h
  · linarith only [h,mul_nonneg hn hr]
  apply le_of_mul_le_mul_right _ (hr.trans_lt h)
  linarith only [hh,mul_le_mul_of_nonneg_left h.le (mul_nonneg hn hr),mul_nonneg hr hp]

lemma beta_pos : 2-a*W≥1/4 := by
  rw [W]
  linarith only [aa,a_upper]

variable (H : Control D N) (F : Seen D T N)
include H F

lemma d_up : ⟪D.mid,T.P⟫+‖T.P‖^2 ≤ err N D.r ‖T.P‖ := by
  have hx := H.model.fees (sq_pos_of_pos H.δp)
  have h0 := hx 0 (D.start T)
  have h1 := mul_nonneg (sub_nonneg.mpr F.cap) (hx (D.start T) 0)
  have h2 := mul_nonneg F.rate.le (hx (D.start T) D.x)
  have h3 : T.t*D.slack≤T.t^2*(N^2*D.r^2) := by
    have hn := H.np
    have ht := F.rate
    linear_combination T.t*H.first+T.t*N*D.r^2*F.inv
  have he : ⟪D.mid,T.P⟫+⟪T.shift,T.P⟫+‖T.P‖^2 ≤ N^2*D.r^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos F.rate)
    linarith only [h0,h1,h2,h3,F.slack_identity]
  have hf := real_inner_le_norm (-T.shift) T.P
  rw [inner_neg_left,norm_neg] at hf
  have hg := hf.trans (mul_le_mul_of_nonneg_right F.shift (norm_nonneg _))
  have hn := H.np
  have hr := H.rn
  unfold err scale
  linarith only [he,hg,mul_nonneg hn.le (sq_nonneg D.r),sq_nonneg (N*D.r),
    mul_nonneg (mul_nonneg hn.le hr) (norm_nonneg T.P),
    mul_nonneg (mul_nonneg (sq_nonneg N) hr) (norm_nonneg T.P)]

lemma first_lower :
    -testCost N*scale D.r ‖T.P‖ - ‖T.P‖^2/16 ≤ ⟪D.mid,T.P⟫+a*⟪D.C,T.P⟫ := by
  let θ := 1/(4*N)
  have hn := H.np
  have hθ : 0<θ := by unfold θ;positivity
  have hu : θ≤1/8 := by
    unfold θ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [H.big]
  have ht : θ≤a*T.t := by
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    linarith only [F.inv,mul_le_mul_of_nonneg_right a_lower (mul_nonneg hn.le F.rate.le)]
  have he := test_direction H F hθ.le (by linarith only [hu]) ht
  have hw : 4*N*θ=1 := mul_div_cancel₀ _ (by positivity)
  have hz : ⟪D.z,T.P⟫=⟪D.mid,T.P⟫+a*⟪D.C,T.P⟫ := by
    rw [Ref.z,inner_add_left,real_inner_smul_left]
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hθ,mul_pow,
    real_inner_smul_right,hz] at he
  apply le_of_mul_le_mul_left _ (show 0<2*θ by positivity)
  unfold testCost
  linear_combination he+θ*‖T.P‖^2*hu - (18+37*N)*scale D.r ‖T.P‖*hw

lemma p_growth : ‖T.P‖≤pCost N*D.r := by
  have h1 := d_up H F
  have h2 := c_up H F
  have h3 := first_lower H F
  have he := err_nn H.np.le H.rn (norm_nonneg T.P)
  have hn := H.np
  have ht := test_pos hn
  have hc := err_pos hn
  have hh := ap
  unfold pCost
  apply absorb (by positivity) H.rn (norm_nonneg _)
  change _≤16*(testCost N+2*errorCost N)*_
  have ha := mul_le_mul_of_nonneg_right au.le he
  unfold err at h1 h2 ha
  unfold errorCost
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hh.le,h3,ha,
    mul_le_mul_of_nonneg_right beta_pos (sq_nonneg ‖T.P‖)]

end PL01.Family.Coin.Noise.Growth
