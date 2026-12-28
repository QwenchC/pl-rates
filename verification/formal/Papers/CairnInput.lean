import Papers.CairnContact
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

def activeWall (D : Deck) (γ s : ℝ) (ρ : D.Id → ℝ) :=
  (D.reply γ s ρ,Trails.EA (D.spike γ s)+⟪D.reply γ s ρ,D.spike γ s⟫-s^2*avg ρ D.slow)
def startPoint (D : Deck) (γ s : ℝ) := D.amplitude γ s • e₀

lemma last_face (D : Deck) (γ s l : ℝ) (ρ : D.Id → ℝ) :
    D.outFee γ s l ρ=D.inFee γ s l ρ+s^2*D.cost+
      ⟪D.diff γ s,D.lift γ s l ρ-D.spike γ s⟫ := by
  rw [inFee,outFee,slack_eq,slack_eq]
  conv_lhs => lhs;rw [dual,D.last_slow,D.last_plane]
  conv_rhs => lhs;lhs;lhs;rw [dual,D.head_slow,D.head_plane]
  rw [diff,inner_sub_left];ring

lemma endpoints (D : Deck) (γ s l : ℝ) (ρ : D.Id → ℝ) (i : D.Id)
    (h₀ : D.time i=0) :
    D.slack γ s l ρ (D.support γ s i)=(1-D.weight i)*D.inFee γ s l ρ+
      D.weight i*D.outFee γ s l ρ+s^2*(D.billAt γ s ρ i-D.weight i*D.cost) := by
  rw [D.last_face,inFee,slack_eq,slack_eq]
  have h : D.dual γ s l ρ i=D.dual γ s l ρ D.head+
      D.weight i*⟪D.diff γ s,D.lift γ s l ρ-D.spike γ s⟫+s^2*D.billAt γ s ρ i := by
    rw [dual,dual,D.head_slow,D.head_plane,plane,inner_add_left,inner_add_left,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      D.dot_shift,D.dot_push,billAt,split,h₀]
    ring
  rw [h];ring
namespace Run
variable (G : D.Run γ s l ρ)
include G

lemma balance : avg ρ (D.dual γ s l ρ)=s^2*avg ρ D.slow+
    ⟪D.reply γ s ρ,D.lift γ s l ρ-D.spike γ s⟫ := by
  unfold dual
  rw [avg_add,avg_scale,mix_inner,mixed γ s G.prob]

lemma touch : (D.activeWall γ s ρ).2=D.level γ s l ρ+⟪D.reply γ s ρ,D.lift γ s l ρ⟫ := by
  rw [activeWall,level,G.balance,inner_sub_right]
  dsimp only
  ring

lemma charge_nn : 0≤avg ρ D.slow :=
  G.prob.ge (fun i _ => mul_nonneg (D.weight_mem i).1 (D.positive i).1)

lemma position :
    ‖D.lift γ s l ρ-D.spike γ s‖^2 ≤ l*⟪e₀,D.lift γ s l ρ-D.spike γ s⟫ := by
  have h := G.test D.head
  rw [G.balance] at h
  conv_rhs at h => rw [dual,D.head_slow,D.head_plane]
  have he : D.lift γ s l ρ-D.spike γ s=l • e₀+D.reply γ s ρ-D.spike γ s := rfl
  rw [←real_inner_self_eq_norm_sq]
  conv_lhs => lhs;rw [he]
  rw [inner_sub_left,inner_add_left,real_inner_smul_left]
  linarith only [h,mul_nonneg (sq_nonneg s) G.charge_nn]

lemma side_pos : D.amplitude γ s≤⟪e₀,D.lift γ s l ρ⟫ := by
  rcases G.input.eq_or_lt with h|h
  · have he := G.position
    rw [←h,zero_mul] at he
    have hh := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _))))
    rw [←h,hh,real_inner_comm,D.spike_axis]
  have he := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans G.position) h
  rw [inner_sub_right,real_inner_comm (D.spike γ s),D.spike_axis] at he
  exact sub_nonneg.mp he
end Run

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
