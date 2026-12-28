import Papers.CairnUniform
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
variable (D)

def partA (γ s q r : ℝ) := X^2*D.S.data.Xc*(1-γ*s^2)+⟪extra q r,D.spike γ s⟫
def partB (γ s q r : ℝ) := X*Y*D.S.c*(1-γ*s^2)+⟪extra q r,D.tail γ s⟫
def projection (γ s q r : ℝ) (ρ : D.Id → ℝ) :=
  (1-D.track s ρ)*D.partA γ s q r+D.track s ρ*D.partB γ s q r+q*D.Rbar ρ+
    ⟪barrier γ s q r,D.balance ρ⟫

lemma out_axis (γ s q r : ℝ) : ⟪barrier γ s q r,e₀⟫=0 := by
  simp [barrier,edge,extra,inner_add_left,real_inner_smul_left]
lemma out_e (γ s q r : ℝ) : ⟪barrier γ s q r,e₃⟫=s*q := by
  simp [barrier,edge,extra,inner_add_left,real_inner_smul_left]

lemma dot_A (γ s q r : ℝ) : ⟪barrier γ s q r,D.spike γ s⟫=s^2*D.partA γ s q r := by
  rw [barrier,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    partA,edge,spike,e₃_quad,dot_quad]
  ring
lemma dot_B (γ s q r : ℝ) : ⟪barrier γ s q r,D.tail γ s⟫=s^2*D.partB γ s q r := by
  rw [barrier,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    partB,edge,tail,e₃_quad,dot_quad]
  ring

lemma project (γ s q r : ℝ) (ρ : D.Id → ℝ) :
    ⟪barrier γ s q r,D.reply γ s ρ⟫=s^2*D.projection γ s q r ρ := by
  simp only [reply,diff,inner_add_right,real_inner_smul_right,inner_sub_right,D.dot_A,D.dot_B,
    out_e,projection]
  ring

lemma project_zero (γ q r : ℝ) (ρ : D.Id → ℝ) :
    D.projection γ 0 q r ρ=D.reading ρ q r := by
  have hx := xp
  have hy := yp
  have ha := ap
  simp only [projection,track,partA,partB,zero_barrier,extra,D.spike_base,D.tail_base,
    balance,push,dot_quad,reading,headVal]
  field_simp
  ring

lemma first_gap (γ s : ℝ) :
    ‖D.startPoint γ s-D.spike γ s‖^2=s^4*X^2*(D.S.data.U^2+D.S.data.Xc^2) := by
  rw [startPoint,norm_sub_sq_real,real_inner_smul_left,norm_smul,norm_e₀,
    Real.norm_eq_abs,mul_pow,sq_abs,spike,sq_quad,e₀_quad]
  ring

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
