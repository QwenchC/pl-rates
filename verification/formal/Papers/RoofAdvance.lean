import Papers.RoofStable
import Papers.RoofStart
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

namespace Next
variable {C : Chamber E ξ R} {D : Chamber E c R}
variable (H : Next C D e κ y)
include H

lemma advance (hy : 0<y) (hν : 0<ν) (hk : k ≤ N)
    (hs : 0<k → (req κ y+ν*R)^2 ≤ 2*κ*q) (hd : d+2 ≤ finrank ℝ C.Pᗮ)
    (ht : Stable C N k d ν q) (hl : threshold κ y ≤ 1) (hn : ν ≤ 1/2)
    (hR : 2*ν*R ≤ y) (hr : r ≤ threshold κ y-y*(2*ν*R)) (hq : r ≤ q) :
    Stable D N (k+1) d ν r := by
  intro M ha
  apply (H.predict_batch hy hν hk hs hd ht ha).imp
  rintro T ⟨hu,hv⟩ i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact hq.trans (hu _ h)
  exact hr.trans (H.height hy hl hν hn hR hv)

lemma last (hy : 0<y) (hν : 0<ν) (hs : (req κ y+ν*R)^2 ≤ 2*κ*q)
    (hd : d+2 ≤ finrank ℝ C.Pᗮ) (ht : Stable C N N d ν q)
    (hl : floorVal κ y ≤ 1) (hr : r ≤ floorVal κ y-y*ν*(R+2)) (ha : Allowed A₀ N) :
    Often ν d (count (N+1)) (fun T => r ≤ D.fn.f (issued D.fn A₀ N T)) := by
  apply (H.predict_batch hy hν le_rfl (fun _ => hs) hd ht ha).imp
  exact fun _ h => hr.trans (H.output hy hl hν h.2)

end Next

omit [MeasurableSpace E] [BorelSpace E] in
lemma Often.integrate {m : ℕ} (hr : r ≤ 1)
    (h : Often ν d m (fun T => r ≤ F.f (issued F A₀ N T))) :
    ENNReal.ofReal r ≤
      (∫⁻ T,hitCost F A₀ N T ∂(Relative.OneQuery.Haar.avg E))+m*allowance ν d := by
  obtain ⟨g,hg,hb,ht⟩ := h
  have hl (T : Rot E) : ENNReal.ofReal r ≤ hitCost F A₀ N T+g T := by
    rcases lt_or_ge (g T) 1 with h1|h1
    · exact (ENNReal.ofReal_le_ofReal (ht T h1)).trans le_self_add
    exact ((ENNReal.ofReal_le_one.mpr hr).trans h1).trans le_add_self
  have hi := lintegral_mono (μ:=Relative.OneQuery.Haar.avg E) hl
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_right _ hg] at hi
  exact hi.trans (add_le_add le_rfl hb)

end PL01.Family.Oracle.Ill.Roof
