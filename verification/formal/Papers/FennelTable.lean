import Papers.FennelFree
import Papers.FennelOnce
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Search
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L μ ν : ℝ} {f : E → ℝ} {g : E → E} {I : Set ℝ} {N : ℕ}

open Check
def eight (x y : ℝ) := |x-y| < 1/(2*10^8)
def row {ℓ : ℝ} (hi : Interior (1/2) ℓ) (a b q t : ℝ) :=
  eight (1+critical (param hi) 0) a ∧ eight (bestStep (1/2) ℓ) b ∧
  eight (optimum (1/2) ℓ) q ∧ eight (1+boundary (param hi)) t

lemma in_eight {x y l u : ℝ} (h : x∈Ioo l u)
    (hl : y-1/(2*10^8)≤l) (hu : u≤y+1/(2*10^8)) : eight x y := by
  rw [eight,abs_lt]
  constructor <;> linarith only [h.1,h.2,hl,hu]

theorem table :
    row goodG 1.25209356 1.32358828 0.18249316 1.45742711 ∧
    row goodC 1.23777460 1.36050415 0.16210945 1.41421356 ∧
    row goodP 1.23253930 1.36600846 0.15297660 1.39802567 ∧
    eight (bestStep (1/2) (1/2)) 1.33333333 ∧ eight (optimum (1/2) (1/2)) 0.11111111 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [row,unrestricted_best (by norm_num) (by norm_num),optimum,
      unrestricted_best (by norm_num) (by norm_num),G_eq,first_break,last_break]
    have hb : PL01.bestStep (1/2)<2 := by linarith only [PL01.Numeric.example_best.1.2]
    have ha : 0<PL01.bestStep (1/2) := by linarith only [PL01.Numeric.example_best.1.1]
    rw [unrestricted (by norm_num) (by norm_num) ha hb]
    exact ⟨in_eight PL01.Numeric.example_breaks.1 (by norm_num) (by norm_num),
      in_eight PL01.Numeric.example_best.1 (by norm_num) (by norm_num),
      in_eight PL01.Numeric.example_best.2 (by norm_num) (by norm_num),
      in_eight PL01.Numeric.example_breaks.2 (by norm_num) (by norm_num)⟩
  · rw [row,C_eq]
    exact ⟨in_eight convex_breaks.1 (by norm_num) (by norm_num),
      in_eight convex_best_digits.1 (by norm_num) (by norm_num),
      in_eight convex_best_digits.2 (by norm_num) (by norm_num),
      in_eight convex_breaks.2 (by norm_num) (by norm_num)⟩
  · rw [row,P_eq]
    exact ⟨in_eight phase_low (by norm_num) (by norm_num),
      in_eight positive_best_digits.1 (by norm_num) (by norm_num),
      in_eight positive_best_digits.2 (by norm_num) (by norm_num),
      in_eight phase_high (by norm_num) (by norm_num)⟩
  have hh : Valid (1/2) (1/2) := by constructor <;> norm_num
  rw [(endpoint_values hh (.inl rfl)).1,(endpoint_values hh (.inl rfl)).2]
  norm_num [eight]

end PL01.Family.Search
