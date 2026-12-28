import Papers.CairnWall
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

def slack (D : Deck) (γ s l : ℝ) (ρ : D.Id → ℝ) (Z : Base × ℝ) :=
  D.level γ s l ρ-(Z.2-⟪Z.1,D.lift γ s l ρ⟫)
def inFee (D : Deck) (γ s l : ℝ) (ρ : D.Id → ℝ) :=
  D.slack γ s l ρ (D.support γ s D.head)
def outFee (D : Deck) (γ s l : ℝ) (ρ : D.Id → ℝ) :=
  D.slack γ s l ρ (D.support γ s D.last)

lemma slack_eq (D : Deck) (γ s l : ℝ) (ρ : D.Id → ℝ) (i : D.Id) :
    D.slack γ s l ρ (D.support γ s i)=D.dual γ s l ρ i-avg ρ (D.dual γ s l ρ) := by
  rw [slack,support,level]
  conv_rhs => lhs;rw [dual,inner_sub_right]
  dsimp only
  ring

lemma price_eq (D : Deck) (γ : ℝ) (hs : 0< s) (l : ℝ) (ρ : D.Id → ℝ) (i : D.Id) :
    D.dual γ s l ρ i=D.dual γ s l ρ D.head+
      s^2*(D.sample γ).amount s (D.tag γ s l ρ) ρ i := by
  rw [dual,dual,D.head_slow,D.head_plane,plane,inner_add_left,inner_add_left,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    D.dot_shift,D.dot_push,Sample.amount,sample,tag]
  dsimp only [billAt]
  field_simp
  ring
namespace Run
variable (G : D.Run γ s l ρ)
include G

lemma billed (hs : 0< s) :
    avg ρ (D.dual γ s l ρ)=D.dual γ s l ρ D.head+
      s^2*(D.sample γ).value s (D.tag γ s l ρ) ρ := by
  conv_lhs => arg 2;ext i;rw [D.price_eq γ hs l]
  rw [avg_add,G.prob.const,avg_scale];rfl

lemma active (hs : 0< s) :
    (D.sample γ).Winner s (D.tag γ s l ρ) ρ := by
  refine ⟨G.prob,fun i => ?_⟩
  have h := G.test i
  rw [G.billed hs,D.price_eq γ hs l ρ i,add_le_add_iff_left] at h
  exact le_of_mul_le_mul_left h (sq_pos_of_pos hs)
lemma nn (i : D.Id) : 0≤D.slack γ s l ρ (D.support γ s i) := by
  rw [slack_eq];exact sub_nonneg.mpr (G.test i)

lemma a_nn : 0≤D.inFee γ s l ρ := G.nn _
lemma b_nn : 0≤D.outFee γ s l ρ := G.nn _
lemma a_eq (hs : 0< s) :
    D.inFee γ s l ρ= -s^2*(D.sample γ).value s (D.tag γ s l ρ) ρ := by
  rw [inFee,slack_eq,G.billed hs];ring

lemma value_le (hs : 0< s) :
    (D.sample γ).value s (D.tag γ s l ρ) ρ≤0 := by
  have h := G.a_nn
  rw [G.a_eq hs,neg_mul,neg_nonneg] at h
  exact nonpos_of_mul_nonpos_right h (sq_pos_of_pos hs)
end Run

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
