import Papers.ElderThreshold
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Dual
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open MeasureTheory Metric Interp
open scoped RealInnerProductSpace Interval
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R a t x y : ℝ} {X : ℝ → E} {d : Data E} {P T : Law a}

open PL01.Family.TwoQuery.Slate

variable {p Δ η : ℝ}

/-- Coefficient c in the extra term c Δh G₀ in the second update.
    The printed perturbation of Paper III uses c = 0. -/
def Signed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hp : p∈Ioo (0:ℝ) 1) (c : ℝ) : Prop :=
  ∀ (Δ η : ℝ) (g : Data E) (X Y : ℝ → E),
    Probes g (firstStep p-1) (nextStep p) (retained p) Δ (η+Δ*c) →
    Travel (actual hp).a (g 0) X → Travel (actual hp).a (g 1) Y →
    (g 2).val-objective p*(g 0).val+changeTerm (actual hp).P (actual hp).T g Δ η ≤
      -fullCharge (actual hp).P g 0 X-fullCharge (actual hp).T g 1 Y

theorem repaired (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hp : p∈Ioo (0:ℝ) 1) : Signed E hp ((actual hp).P.U 2) := by
  obtain ⟨hP,hT⟩ := summable_ratios (actual hp)
  exact fun _ _ _ _ _ hh hx hy =>
    (certified hp).with_square (actual hp).pos hP hT hh hx hy

/-- Failure with the actual stationary weights, arbitrary negative Δh,
    a zero output perturbation and two constant real paths. -/
theorem strict_failure (hp : p∈Ioo (0:ℝ) 1) (h : p₁<p) (hΔ : Δ<0) :
    ∃ (g : Data ℝ) (X Y : ℝ → ℝ),
      Probes g (firstStep p-1) (nextStep p) (retained p) Δ 0 ∧
      Travel (actual hp).a (g 0) X ∧ Travel (actual hp).a (g 1) Y ∧
      -fullCharge (actual hp).P g 0 X-fullCharge (actual hp).T g 1 Y <
        (g 2).val-objective p*(g 0).val+changeTerm (actual hp).P (actual hp).T g Δ 0 := by
  obtain ⟨g,hg,hx,hy,h₀,h₁,he⟩ := counterexample (certified hp) (active hp h) hΔ
  obtain ⟨hP,hT⟩ := summable_ratios (actual hp)
  refine ⟨g,_,_,hg,hx,hy,?_⟩
  rw [constant_full (actual hp).pos hP h₀,constant_full (actual hp).pos hT h₁]
  exact he

theorem original_iff (hp : p∈Ioo (0:ℝ) 1) : Signed ℝ hp 0 ↔ p≤p₁ := by
  refine ⟨fun he => le_of_not_gt (fun h => ?_),fun h => ?_⟩
  · obtain ⟨g,X,Y,hg,hx,hy,hl⟩ := strict_failure hp h (by norm_num : (-1:ℝ)<0)
    exact hl.not_ge (he (-1) 0 g X Y (by simpa using hg) hx hy)
  simpa only [inactive hp h] using repaired ℝ hp

theorem at_half : ¬ Signed ℝ (p:=1/2) ⟨by norm_num,by norm_num⟩ 0 :=
  fun h => (pOrder.2.2.2.1.trans pOrder.2.2.2.2).not_ge ((original_iff _).mp h)

end PL01.Family.TwoQuery.Dual
