import Papers.CairnFee
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
namespace Aim
variable (G : Aim D)

def J₀ (s : ℝ) := ‖D.spike G.γ s‖^2/2+‖D.tail G.γ s‖^2+‖edge G.γ s‖^2/2-
  ⟪D.spike G.γ s,D.tail G.γ s⟫-⟪D.tail G.γ s,edge G.γ s⟫+s^2*(D.cost+G.toll)

def lip (s q r : ℝ) :=
  (barrier G.γ s q r,-G.J₀ s+⟪barrier G.γ s q r,barrier G.γ s q r⟫/2)

def left (s l : ℝ) (ρ : D.Id → ℝ) := D.inFee G.γ s l ρ
def right (s l : ℝ) (ρ : D.Id → ℝ) (q r : ℝ) :=
  D.slack G.γ s l ρ (G.lip s q r)

lemma right_id (s l : ℝ) (ρ : D.Id → ℝ) (q r : ℝ) :
    G.right s l ρ q r=D.outFee G.γ s l ρ+s^2*(G.toll+D.fare G.γ s q r)+
      ⟪barrier G.γ s q r-D.tail G.γ s,D.reply G.γ s ρ-D.tail G.γ s⟫ := by
  rw [right,outFee,slack,slack,lip,support,D.last_plane,D.last_slow,J₀,Trails.EA]
  dsimp only
  have he := D.barrier_fee G.γ s q r
  simp only [lift,inner_add_right,real_inner_smul_right,inner_sub_left,inner_sub_right,
    out_axis,show ⟪D.tail G.γ s,e₀⟫=0 from quad_e₀ _ _ _ _,norm_sub_sq_real,
    real_inner_comm (D.tail G.γ s) (D.spike G.γ s),
    real_inner_comm (D.tail G.γ s) (edge G.γ s),
    real_inner_self_eq_norm_sq] at he ⊢
  linear_combination he

lemma cut_mean (G₀ : D.Run G.γ s l ρ) (q r : ℝ) :
    G.right s l ρ q r=D.outFee G.γ s l ρ+s^2*(G.toll+D.fare G.γ s q r)+
      avg ρ (D.cut G.γ s q r) := by
  rw [G.right_id]
  unfold cut
  simp only [inner_sub_right,avg_sub,inner_mix,G₀.prob.const,mixed _ _ G₀.prob]
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
