import Papers.DuneDesk
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Interp

def glue (a b : ℝ) (x : E) (y : H) := Interp.mix 1 (√a • x) (√b • y)

lemma glue_zero : glue a₁ b (0:E) (0:H)=0 := by simp [glue,Interp.mix]

lemma glue_add (x u : E) (y v : H) :
    glue a₁ b x y+glue a₁ b u v=glue a₁ b (x+u) (y+v) := by
  simp only [glue,Interp.mix,one_smul,smul_add]
  rfl

lemma glue_smul (t : ℝ) (x : E) (y : H) :
    t • glue a₁ b x y=glue a₁ b (t • x) (t • y) := by
  simp only [glue,Interp.mix,one_smul]
  rw [smul_comm (√a₁) t,smul_comm (√b) t]
  rfl

lemma glue_read (ha : 0≤a₁) (hb : 0≤b) (he : 0≤ε) {x u : E} {y v : H}
    (hx : ‖x-u‖≤ε*‖u‖) (hy : ‖y-v‖≤ε*‖v‖) :
    ‖glue a₁ b x y-glue a₁ b u v‖≤ε*‖glue a₁ b u v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  simp only [glue,Interp.mix_sub,←smul_sub,mul_pow,Interp.mix_sq,norm_smul,Real.norm_eq_abs,
    sq_abs,sq_sqrt ha,sq_sqrt hb]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hb]

end PL01.Family.Coin.Noise.OracleGame
