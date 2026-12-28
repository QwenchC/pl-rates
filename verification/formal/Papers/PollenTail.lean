import Papers.PollenReflect
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

def past (f : Haven E q ε ξ ω R) (ν : ℝ) (X : E) := fee ν f.B X+(fee ν f.C X+fee ν f.D X)
def allFee (f : Haven E q ε ξ ω R) (ν : ℝ) (X : E) := fee ν f.A X+past f ν X

lemma extra_cost (hν : 0 < ν) (h : ¬Narrow f ν X) : 2 ≤ past f ν X := by
  rw [past]
  by_cases hb : Tiny ν f.B X
  · by_cases hc : Tiny ν f.C X
    · have hd : ¬ Tiny ν f.D X := fun hd => h ⟨hb,hc,hd⟩
      exact (fee_large hν (by linarith only [f.D1] : ‖f.D‖ ≤ 3) hd).trans (le_add_self.trans le_add_self)
    exact (fee_large hν f.C3 hc).trans (le_self_add.trans le_add_self)
  exact (fee_large hν f.B3 hb).trans le_self_add

lemma all_cost (hν : 0 < ν) (h : ¬ (Tiny ν f.A X ∧ Narrow f ν X)) : 2 ≤ allFee f ν X := by
  by_cases ha : Tiny ν f.A X
  · exact (extra_cost hν (fun hh => h ⟨ha,hh⟩)).trans le_add_self
  exact (fee_large hν f.A3 ha).trans le_self_add

lemma past_meas (f : Haven E q ε ξ ω R) (ν : ℝ) (X : E) :
    Measurable (fun S : Rot E => past f ν (act S X)) :=
  (fee_meas ν f.B X).add ((fee_meas ν f.C X).add (fee_meas ν f.D X))

lemma all_meas (f : Haven E q ε ξ ω R) (ν : ℝ) (X : E) :
    Measurable (fun S : Rot E => allFee f ν (act S X)) :=
  (fee_meas ν f.A X).add (past_meas f ν X)

lemma total_all (f : Haven E q ε ξ ω R) (ν : ℝ) (X : E) (hd : finrank ℝ E=k+2) :
    ∫⁻ T : Rot E, allFee f ν (act T X) ∂(Relative.OneQuery.Haar.avg E) ≤ 4*allowance ν k := by
  unfold allFee past
  rw [lintegral_add_left (fee_meas ν f.A X),lintegral_add_left (fee_meas ν f.B X),
    lintegral_add_left (fee_meas ν f.C X)]
  refine (add_le_add (fee_all _ _ _ hd) (add_le_add (fee_all _ _ _ hd)
    (add_le_add (fee_all _ _ _ hd) (fee_all _ _ _ hd)))).trans_eq ?_
  ring

lemma total_past (f : Haven E q ε ξ ω R) (ν : ℝ) (X : E) (hd : finrank ℝ (side f.A)=k+2) :
    ∫⁻ T : free (side f.A), past f ν (act (T:Rot E) (across f.A X))
      ∂(Relative.OneQuery.Haar.law (free (side f.A))) ≤ 3*allowance ν k := by
  have hx := in_side.mpr (f.ortho X)
  unfold past
  have hm (J : E) : Measurable (fun T : free (side f.A) => fee ν J (act (T:Rot E) (across f.A X))) :=
    (fee_meas ν J _).comp measurable_subtype_coe
  rw [lintegral_add_left (hm f.B),lintegral_add_left (hm f.C)]
  refine (add_le_add (fee_free ν (in_side.mpr f.axes.ab) hx hd)
    (add_le_add (fee_free ν (in_side.mpr f.axes.ac) hx hd)
      (fee_free ν (in_side.mpr f.ad) hx hd))).trans_eq ?_
  ring

end PL01.Family.Coin.Trails.Arc.Shield.Haven
