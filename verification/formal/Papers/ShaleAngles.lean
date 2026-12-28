import Papers.ShaleLine
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

def narrow (J : Base →ₗᵢ[ℝ] E) (ν : ℝ) (x : E) := ‖project J x‖≤ν*‖x‖

def fine (J : Base →ₗᵢ[ℝ] E) (ν : ℝ) (x : E) := ‖project J x‖≤ν*‖rest J x‖

lemma thin_rest (h : narrow J ν x) (hn : 0≤ν) (hu : ν≤1/2) : fine J (2*ν) x := by
  have h₀ := norm_sub_norm_le (x) (J (project J x))
  rw [J.norm_map] at h₀
  have hx : ‖x‖≤2*‖rest J x‖ := by
    unfold rest
    unfold narrow at h
    linarith only [h₀,h,mul_le_mul_of_nonneg_right hu (norm_nonneg x)]
  exact h.trans ((mul_le_mul_of_nonneg_left hx hn).trans_eq (by ring))

lemma fine_smul (h : fine J ν x) (s : ℝ) : fine J ν (s • x) := by
  have he : rest J (s • x)=s • rest J x := by simp [rest,smul_sub]
  rw [fine,map_smul,he,norm_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma join_small (hx : fine J ν x) (hy : fine J ν y) (he : ⟪x,y⟫=0)
    (hn : 0≤ν) (hu : ν≤1/4) :
    fine J (4*ν) (x+y) := by
  have ha (x : E) (h : fine J ν x) : ‖project J x‖≤ν*‖x‖ := by
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hn
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [decompose J x,sq_nonneg ‖project J x‖]
  rw [show 4*ν=2*(2*ν) by ring]
  apply thin_rest _ (by positivity : 0≤2*ν) (by linarith)
  rw [narrow,map_add]
  refine (norm_add_le _ _).trans ?_
  have hw : ‖x‖+‖y‖≤2*‖x+y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,norm_add_sq_real,he]
    linarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]
  linarith only [ha _ hx,ha _ hy,mul_le_mul_of_nonneg_left hw hn]


end PL01.Family.Coin.Noise.OracleGame.Hidden
