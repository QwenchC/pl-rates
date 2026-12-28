import Papers.ElderCharge
import Papers.TansyOrder
import Papers.DahliaBenchmark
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
open PL01.Family.TwoQuery.Pattern

variable {p : ℝ}
def actual (hp : p∈Ioo (0:ℝ) 1) : Fit := (solution_all hp.1 hp.2).1.1.fit
lemma certified (hp : p∈Ioo (0:ℝ) 1) :
    Certificate (actual hp).P (actual hp).T (objective p) (firstStep p-1)
      (nextStep p) (retained p) := by
  have h := (solution_all hp.1 hp.2).1.1.stationary.certificate
  rw [(parameters hp.1 hp.2).1,(parameters hp.1 hp.2).2,firstStep,add_sub_cancel_left]
  exact h

lemma mass_eq (hp : p∈Ioo (0:ℝ) 1) :
    (actual hp).P.U 2=1/(chosen p).inv*(chosen p).g*(chosen p).s/(chosen p).z := by
  rw [Fit.u₂];rfl

lemma inactive (hp : p∈Ioo (0:ℝ) 1) (h : p≤p₁) : (actual hp).P.U 2=0 := by
  have he := (coord_to ((ordered.1.trans ordered.2.1).trans ordered.2.2.1).le hp).mpr h
  have hw := h.trans (pOrder.2.2.2.1.trans pOrder.2.2.2.2).le
  rw [mass_eq,chosen,ite_eq_left hw,lowChart,firstHalf]
  split
  · change 1/_*0*_/_=0
    ring
  split
  · change 1/_*0*_/_=0
    ring
  rw [midShape,ite_eq_left he]
  next h₀ h₁ =>
    have hc : Slate.coordinate p∈Icc Gamma.mark Beta.mark := ⟨(le_of_not_ge h₁),he⟩
    have hf : (Beta.shape (Slate.coordinate p)).s=0 := (Beta.regular (Beta.domain hc)).eq1
    rw [hf,mul_zero,zero_div]

lemma active (hp : p∈Ioo (0:ℝ) 1) (h : p₁<p) : 0<(actual hp).P.U 2 := by
  obtain ⟨hg,hs⟩ : 0<(chosen p).g ∧ 0<(chosen p).s := by
    rcases le_total p (1/2) with hu|hu
    · have hl : p∈partI p₁ (1/2) := ⟨⟨h.le,hu⟩,hp⟩
      have ht := Alpha.domain (aBound hl)
      have he : Beta.mark<Slate.coordinate p := by
        have hc := (ordered.1.trans ordered.2.1).trans ordered.2.2.1
        rw [← coord_ratio hc.le]
        exact coordinate_strict ⟨Slate.ratio_pos hc,Slate.ratio_lt _⟩ hp h
      have hv := JoinOne.crosses.right _ ht he
      have hr := (Alpha.regular ht).good (by linarith [ht.1]) hv.le
      rw [fourthMatch hl]
      exact ⟨div_pos hr.y hr.k,hv⟩
    have hl : p∈partI (1/2) 1 := ⟨⟨hu,hp.2.le⟩,hp⟩
    have hr := Upper.good (uBound hl)
    rw [lastMatch hl]
    exact ⟨mul_pos (sq_pos_of_pos hr.pos) hr.g,mul_pos (sq_pos_of_pos hr.pos) hr.V⟩
  have H := (solution_all hp.1 hp.2).1.1
  rw [mass_eq]
  exact div_pos (mul_pos (mul_pos (one_div_pos.mpr H.inv_gt) hg) hs) H.height

theorem threshold (hp : p∈Ioo (0:ℝ) 1) : (actual hp).P.U 2=0 ↔ p≤p₁ :=
  ⟨fun he => le_of_not_gt (fun h => (active hp h).ne' he),inactive hp⟩

end PL01.Family.TwoQuery.Dual
