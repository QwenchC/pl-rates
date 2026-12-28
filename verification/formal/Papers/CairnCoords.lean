import Papers.FlumePad
import Papers.ShaleResult
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

def e₀ : Base := EuclideanSpace.single 0 1
def e₁ : Base := EuclideanSpace.single 1 1
def e₂ : Base := EuclideanSpace.single 2 1
def e₃ : Base := EuclideanSpace.single 3 1
def quad (x y z w : ℝ) := x • e₀+y • e₁+z • e₂+w • e₃

@[fun_prop] lemma quad_cont {Y : Type} [TopologicalSpace Y] {a b c d : Y → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun y => quad (a y) (b y) (c y) (d y)) := by unfold quad;fun_prop

@[simp] lemma e₀_quad (x y z w : ℝ) : ⟪e₀,quad x y z w⟫=x := by
  simp only [quad,inner_add_right,real_inner_smul_right]
  simp +decide [e₀,e₁,e₂,e₃,EuclideanSpace.inner_single_left]

@[simp] lemma quad_e₀ (x y z w : ℝ) : ⟪quad x y z w,e₀⟫=x := by
  rw [real_inner_comm,e₀_quad]

@[simp] lemma e₁_quad (x y z w : ℝ) : ⟪e₁,quad x y z w⟫=y := by
  simp only [quad,inner_add_right,real_inner_smul_right]
  simp +decide [e₀,e₁,e₂,e₃,EuclideanSpace.inner_single_left]

@[simp] lemma quad_e₁ (x y z w : ℝ) : ⟪quad x y z w,e₁⟫=y := by
  rw [real_inner_comm,e₁_quad]

@[simp] lemma e₂_quad (x y z w : ℝ) : ⟪e₂,quad x y z w⟫=z := by
  simp only [quad,inner_add_right,real_inner_smul_right]
  simp +decide [e₀,e₁,e₂,e₃,EuclideanSpace.inner_single_left]

@[simp] lemma quad_e₂ (x y z w : ℝ) : ⟪quad x y z w,e₂⟫=z := by
  rw [real_inner_comm,e₂_quad]

@[simp] lemma e₃_quad (x y z w : ℝ) : ⟪e₃,quad x y z w⟫=w := by
  simp only [quad,inner_add_right,real_inner_smul_right]
  simp +decide [e₀,e₁,e₂,e₃,EuclideanSpace.inner_single_left]

@[simp] lemma quad_e₃ (x y z w : ℝ) : ⟪quad x y z w,e₃⟫=w := by
  rw [real_inner_comm,e₃_quad]

lemma dot_quad (x y z w a b c d : ℝ) :
    ⟪quad x y z w,quad a b c d⟫=x*a+y*b+z*c+w*d := by
  conv_lhs => lhs;unfold quad
  simp only [inner_add_left,real_inner_smul_left,e₀_quad,e₁_quad,e₂_quad,e₃_quad]
lemma sq_quad (x y z w : ℝ) : ‖quad x y z w‖^2=x^2+y^2+z^2+w^2 := by
  rw [←real_inner_self_eq_norm_sq,dot_quad];ring

@[simp] lemma norm_e₀ : ‖e₀‖=1 := by simp [e₀]
@[simp] lemma norm_e₃ : ‖e₃‖=1 := by simp [e₃]
@[simp] lemma side : ⟪e₃,e₀⟫=0 := by simp +decide [e₀,e₃,EuclideanSpace.inner_single_left]

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
