import Papers.TrailArcGame
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds

open Coin.Finite
open scoped Topology
variable {p : ℝ} {d : ℕ}
theorem four (h : Band p (eta p)) (hd : 4 ≤ d) :
    floor₃ p ≤ fixed p d ∧ fixed p d ≤ informed p ∧ informed p ≤ ceil₃ p := by
  have hs := lower_dim h hd
  have hi : hardAt p d ⊆ hard p := subset_iUnion (hardAt p) d
  have hb : BddAbove (hard p) := ⟨ceil₃ p,fun _ => ceiling h⟩
  exact ⟨le_csSup (hb.mono hi) hs,csSup_le_csSup hb ⟨_,hs⟩ hi,
    csSup_le ⟨_,hi hs⟩ (fun _ => ceiling h)⟩

lemma lower_curve : Accurate floor₃ C₃ := lower₃
lemma upper_curve : Accurate ceil₃ C₃ := upper₃

theorem four_sharp (hd : 4 ≤ d) : Accurate (fun p => fixed p d) C₃ :=
  lower_curve.squeeze upper_curve (bands.mono fun _ h =>
    ⟨(four h hd).1,(four h hd).2.1.trans (four h hd).2.2⟩)

theorem informed_sharp : Accurate informed C₃ :=
  lower_curve.squeeze upper_curve (bands.mono fun _ h =>
    let hr := four h (le_refl 4)
    ⟨hr.1.trans hr.2.1,hr.2.2⟩)

end Arc

end Coin.Trails
end PL01.Family
