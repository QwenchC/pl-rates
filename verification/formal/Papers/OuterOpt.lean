import Papers.OuterValue
/-! IV Proposition 2, endpoint optimality at all positive horizons. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β : ℝ}

namespace Outer
variable {t : ℝ}

lemma strict_from {a b : ℝ} (A : Exact p ℓ t a) (B : Exact p ℓ β b) (ha : 0 ≤ a)
    (hab : a < b) {N : ℕ} (hn : 0 < N) :
    sSup (ratios p ℓ t N) < sSup (ratios p ℓ β N) := by
  rw [(A.worst N).csSup_eq,(B.worst N).csSup_eq]
  exact pow_lt_pow_left₀ hab ha (by omega)

theorem strong_opt (hp : 0 < p) (hu : p ≤ 1) (hb : 0 < β)
    (hne : β ≠ (1+p)/2) {N : ℕ} (hn : 0 < N) :
    sSup (ratios p p ((1+p)/2) N) < sSup (ratios p p β N) := by
  have hm : 0 < (1+p)/2 := by positivity
  refine strict_from (strong hp hu hm) (strong hp hu hb)
    (div_nonneg (le_max_of_le_left (abs_nonneg _)) hm.le) ?_ hn
  rcases hne.lt_or_gt with h|h
  · rw [strong_left hm (by linarith) hu,strong_left hb (by linarith) hu,
      div_lt_div_iff₀ hm hb]
    linarith
  rw [strong_right (by linarith : 1+p ≤ 2*((1+p)/2)) hu,
    strong_right (by linarith : 1+p ≤ 2*β) hu,div_lt_div_iff₀ hm hb]
  linarith only [mul_lt_mul_of_pos_left h hp]

theorem unit_opt (hl : -1 ≤ ℓ) (hu : ℓ < 1) (hb : 0 < β)
    (hne : β ≠ cut ℓ) {N : ℕ} (hn : 0 < N) :
    sSup (ratios 1 ℓ (cut ℓ) N) < sSup (ratios 1 ℓ β N) := by
  obtain ⟨hc,_,hx,_,he⟩ := cut_spec (β:=cut ℓ) hu.le
  have h := unit hl hu.le hc
  rw [ite_eq_left le_rfl] at h
  have ha : 0 ≤ cut ℓ-ℓ := sub_nonneg.mpr hx
  refine strict_from h (unit hl hu.le hb) (div_nonneg ha (by positivity)) ?_ hn
  split_ifs with hs
  · have hy := sub_nonneg.mpr (hx.trans hs)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [lt_of_le_of_ne hs (Ne.symm hne)]
  rw [sub_self,zero_mul] at he
  have h0 : (cut ℓ-ℓ)/(cut ℓ-ℓ+1) = (1-cut ℓ)/cut ℓ := by
    rw [div_eq_div_iff (by positivity) hc.ne']
    linarith only [he]
  rw [h0,div_lt_div_iff₀ hc hb]
  linarith [lt_of_not_ge hs]
end Outer
end PL01.Family.PG
