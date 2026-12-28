import Papers.FixedProbe
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}
omit [CompleteSpace E] in
lemma centered (hu : b-α ≠ 0) (P U A B R : E) :
    ⟪α • A+b • R,P⟫=b*⟪U+B+R,P⟫-(b-α)*⟪U+(b/(b-α)) • B,P⟫-α*⟪U-A,P⟫ := by
  simp only [inner_add_left,real_inner_smul_left,inner_sub_left]
  field_simp
  ring

def charge (n : ℕ) (e : ℝ) := (9*25^n+14)*e

variable {w : E}
namespace Probe
variable (m : Probe F n e α t D₀ x y w z P U A B R Z)
include m

lemma keep : (1-t)*gain F x D₀ t ≤ 2*25^n*value F x D₀ t+charge n e := by
  have hb : (factor n α) ∈ Icc (2:ℝ) 4 := factor_bounds m.mode m.len
  have ha : α ∈ Icc (0:ℝ) 1 := by rcases m.mode with h|h <;> simp [h]
  have hu : 1 ≤ (factor n α)-α := by linarith only [hb.1,ha.2]
  have hp : 0 ≤ (factor n α)-α := by linarith only [hu]
  have hj := centered (show (factor n α)-α ≠ 0 by linarith only [hu]) P U A B R
  rw [←m.weights] at hj
  have hv : ((factor n α)-α)*((1-t)*gain F x D₀ t) ≤ 25^n*‖P‖^2+charge n e := by
    unfold charge
    have h₁ := mul_le_mul_of_nonneg_left m.first hp
    have h₂ := mul_le_mul_of_nonneg_left m.second ha.1
    have hz := mul_le_mul_of_nonneg_left m.mass (show 0 ≤ (factor n α) by linarith only [hb.1])
    have ht := m.tested
    linarith only [hj,h₁,h₂,hz,ht,
      mul_nonneg (by linarith only [hb.1,ha.2] : 0 ≤ (factor n α)-2*α) (m.ok y x),
      mul_nonneg (by linarith only [hb.1,ha.2] : 0 ≤ 3*(factor n α)/4-α) (sq_nonneg ‖P‖),
      mul_le_mul_of_nonneg_right hb.2 m.err,m.err]
  have he : ‖P‖^2/2 ≤ value F x D₀ t := by
    rw [value,←m.pos,←m.diff]
    exact rem_lower m.ok x y
  have hε := m.err
  have hm : 25^n*‖P‖^2+charge n e ≤ 2*25^n*value F x D₀ t+charge n e := by
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 25^n)]
  rcases le_total ((1-t)*gain F x D₀ t) 0 with h|h
  · exact h.trans ((by unfold charge; positivity : 0 ≤ 25^n*‖P‖^2+charge n e).trans hm)
  exact (le_mul_of_one_le_left h hu).trans (hv.trans hm)

end Probe

end Coin.Fixed
end PL01.Family
