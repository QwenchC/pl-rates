import Papers.AnalyticEdge
import Papers.RegularLimits
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Saturated
variable {q : ℝ} {o : E} {N : ℕ}

theorem analytic_sup (H : Valid p ℓ) (he : 0≤e) (h : ℝ) (N : ℕ) :
    IsLUB (analyticRatios p ℓ h e N) (factorSq p ℓ h e^N) := by
  constructor
  · rintro _ ⟨G,V,hg,hx,hs,rfl⟩
    exact (div_le_iff₀ hx).mpr (Relative.iterate (sharp H he h).1
      (factor_nonneg H he h) hg.pl hg.low hg.nn V N hs)
  intro c hc
  rcases le_or_gt h 0 with hh|hh
  · rw [negative H hh he]
    exact hc (radial H he h N)
  rcases le_or_gt 1 e with he'|he'
  · rw [uncontrolled H he' h]
    exact hc (radial H he h N)
  rcases le_or_gt h 1 with h1|h1
  · rw [small_eq H hh.le h1 he he'.le]
    exact hc (edge_l H he h N)
  by_cases hi : Interior p ℓ
  · rcases lt_or_ge h (Direct.stop (param hi) e) with h2|h2
    · by_contra! hlt
      obtain ⟨q,hq,r,hr,F,o,V,hb,hl,hx,hs,hv⟩ :=
        near_price hi he he' (h:=h) (N:=N) ⟨h1,h2⟩ hlt
      obtain ⟨G,W,hg,h0,hw,hc'⟩ :=
        smooth_read hb hl H.hp hq V he hs hx (hv ▸ mul_lt_mul_of_pos_right hr hx)
      exact hc'.not_ge ((div_le_iff₀ h0).mp (hc
        (show G.f (W N)/G.f (W 0)∈analyticRatios p ℓ h e N from ⟨G,W,hg,h0,hw,rfl⟩)))
    rw [high_value hi h1 he (le_of_not_gt (mt (Direct.stop_iff _ he he' h1.le).mpr h2.not_gt))]
    exact hc (edge_r H he h N)
  rw [strong_eq H hi h1 he,bench]
  rcases le_total (left p h e) (right h e) with ht|ht
  · rw [max_eq_right ht]
    exact hc (edge_r H he h N)
  rw [max_eq_left ht]
  exact hc (edge_l H he h N)

theorem analytic_excluded (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (hh : h∈Ioo 1 (Direct.stop (param H) e)) (hn : 0<N) :
    factorSq p ℓ h e^N∉analyticRatios p ℓ h e N := by
  rintro ⟨G,V,hg,hx,hs,heq⟩
  have hit := ((eq_div_iff hx.ne').mp heq).symm
  clear heq
  have hu := (sharp (E:=Plane) H.valid he h).1 G hg.pl hg.low hg.nn
  have hr := Saturated.rate_pos H he he' h
  have ht : G.f (V 1)=factorSq p ℓ h e*G.f (V 0) := by
    induction N with
    | zero => omega
    | succ i ih =>
      by_cases hz : i=0
      · subst i
        simpa using hit
      have hs' := fun j (hj : j < i) => hs j (Nat.lt_succ_of_lt hj)
      have hu' := hu _ _ (hs i (Nat.lt_succ_self i))
      rw [hit,pow_succ',mul_assoc] at hu'
      have hti := le_antisymm (Relative.iterate (sharp H.valid he h).1 hr.le
        hg.pl hg.low hg.nn V i hs') (le_of_mul_le_mul_left hu' hr)
      exact ih (Nat.pos_of_ne_zero hz) hs' hti
  exact strict_nondiff H he he' hh ⟨hg.pl,hg.low,hg.nn,hg.unique.exists⟩ hx
    (hs 0 hn) ht (second_order (contDiff_iff_contDiffAt.mpr
      fun z => (hg.analytic z).contDiffAt) _)

end Relative.Return
end PL01.Family
