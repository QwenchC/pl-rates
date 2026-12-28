import Papers.DuneValue
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {F : Smooth E}

abbrev Trial := ℝ × ℝ × ℝ
structure Desk (p ε : ℝ) where
  space : Ultra.Model.{0} p 0
  first : space.V
  next : ℝ → space.V
  a : ‖first-negGrad space.F 0‖≤ε*‖negGrad space.F 0‖
  b : ∀ t,‖next t-negGrad space.F (t • first)‖≤ε*‖negGrad space.F (t • first)‖

def packed (F : Smooth E) (hF : ConvexPL p F) (h₀ : F.f 0=1) : Ultra.Model.{0} p 0 :=
  ⟨E,F,h₀,fun x => hF.2.2.1 (mem_range_self x),hF.2.1,hF.1⟩

namespace Desk
variable (A : Desk p ε)
def loss (q : Trial) := A.space.F.f (q.2.1 • A.first+q.2.2 • A.next q.1)
lemma admissible (hp : 0<p) : ConvexPL p A.space.F :=
  ⟨A.space.lower,A.space.pl,Interp.to_target hp A.space.pl A.space.nn⟩
lemma bounded : ‖A.first‖≤(1+ε)*‖negGrad A.space.F 0‖ := by
  linarith only [norm_le_norm_sub_add A.first (negGrad A.space.F 0),A.a]
lemma bounded_next (t : ℝ) : ‖A.next t‖≤(1+ε)*‖negGrad A.space.F (t • A.first)‖ := by
  linarith only [norm_le_norm_sub_add (A.next t) (negGrad A.space.F (t • A.first)),A.b t]
end Desk

def results {ι : Type} (p ε : ℝ) (T : ι → Trial) : Set (ι → ℝ) :=
  Set.range fun A : Desk p ε => fun i => A.loss (T i)

end PL01.Family.Coin.Noise.OracleGame
