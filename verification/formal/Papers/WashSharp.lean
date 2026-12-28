import Papers.WashSandwich
import Papers.TrailSharp
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Seeds Coin.Finite Asymptotics

theorem full_sharp : Accurate full C₃ :=
  margin.squeeze upper_curve (bands.mono fun _ h =>
    let hh := sandwich h
    ⟨hh.1,hh.2.1.trans hh.2.2⟩)

theorem tri_sharp : Accurate (fun p => atoms p 3) C₃ :=
  full_sharp.squeeze upper_curve (bands.mono fun _ h => (sandwich h).2)

theorem bi_sharp : Accurate (fun p => atoms p 2) C₂ :=
  two_sharp.squeeze upper₂ (bands.mono fun p h => ⟨discrete p (by decide),two_bound h⟩)

theorem main_rate :
    (fun p => full p-(1-2*W a₀^2*p+3/2*a₀*W a₀^2*(4*W a₀/a₀)^(2/3:ℝ)*p^(5/3:ℝ)))
    =O[𝓝[>] (0:ℝ)] (fun p => p^2) := by
  have he : K₃^2=(4*W a₀/a₀)^(2/3:ℝ) := by
    rw [K₃,root3,←Real.rpow_mul_natCast (div_nonneg (mul_nonneg
      (by norm_num) W_pos.le) a_pos.le)]
    norm_num
  simpa only [Accurate,series,C₃,he] using full_sharp

lemma gap_transfer {c : ℝ} (h : Band p (eta p))
    (hc : (actual (eta p)).value+c*p^(5/3:ℝ) ≤ dimensional p 2 2 9) :
    atoms p 3 + c*p^(5/3:ℝ) ≤ atoms p 2 :=
  (add_le_add (three_bound h) le_rfl).trans
    (hc.trans ((at_dim p (by decide) 2 9).trans (discrete p (by decide))))

theorem finite_gaps (hp : 0 < p) (hs : p ≤ 1/216000000001) :
    atoms p 3 + 0.17*p^(5/3:ℝ) ≤ atoms p 2 ∧
    (p ≤ 1/1000000000000 → atoms p 3 + 0.87*p^(5/3:ℝ) ≤ atoms p 2) :=
  ⟨gap_transfer (band hp hs) (separation hp hs).1,
    fun h => gap_transfer (band hp hs) (separation_fine hp h).1⟩

end PL01.Family.Coin.Trails.Arc.Shield
