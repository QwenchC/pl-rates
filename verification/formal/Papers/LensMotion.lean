import Papers.LensDiff
import Papers.ShadowPrice
/-! Unit velocity of the moving-wall arc and evolution of its multiplier. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

namespace Lens
variable (H : Lens a l d T)
include H

lemma dwall (h : t ∈ Ico (0:ℝ) T) :
    HasDerivAt (wall a l d) (l • aim a l d t) t := by
  have h₁ := (H.db h).smul (H.dray h)
  have h₂ := ((hasDerivAt_id' t).const_mul a).smul (H.daim h)
  have hb := H.bp h
  convert h₁.add h₂ using 1 <;> try rfl
  match_scalars <;> field_simp <;> ring

lemma dprice (h : t ∈ Ico (0:ℝ) T) :
    HasDerivAt (price a l d) (((a-l)/bar a l d t^3) • wall a l d t) t := by
  have hb := H.bp h
  convert ((H.db h).inv hb.ne').smul (H.daim h) using 1 <;> try rfl
  simp only [Pi.inv_apply,wall,polar,aim]
  match_scalars <;> field_simp

omit H in
lemma cwall : Continuous (wall a l d) := by
  unfold wall polar
  have h₁ : Continuous ray := continuous_iff_continuousAt.mpr fun t => (ray_d t).continuousAt
  have h₂ : Continuous side := continuous_iff_continuousAt.mpr fun t => (side_d t).continuousAt
  unfold phase theta bar
  fun_prop

lemma cprice (ht : t ∈ Ico (0:ℝ) T) (hs : 0 ≤ s) :
    ContinuousOn (price a l d) (Icc s t) := by
  intro x hx
  exact (H.dprice (t:=x) ⟨hs.trans hx.1,hx.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt

lemma arc_short (ht : t ∈ Icc (0:ℝ) T) (hs : s ∈ Icc (0:ℝ) T) :
    ‖wall a l d t-wall a l d s‖ ≤ l*|t-s| := by
  have h : LipschitzOnWith ⟨l,H.hl.le⟩ (wall a l d) (Ico 0 T) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => ?_
    apply (convex_Ico _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun u => l • aim a l d u) _ _ hy hx
    · intro u hu; exact (H.dwall hu).hasDerivWithinAt
    · intro u _
      change ‖l • aim a l d u‖ ≤ l
      simp [norm_smul,aim,ns,abs_of_pos H.hl]
  have h' := h.closure (cwall (a:=a) (l:=l) (d:=d)).continuousOn
  rw [closure_Ico H.ht.ne] at h'
  exact lipschitzOnWith_iff_norm_sub_le.mp h' ht hs

end Lens

end Interp.Anchor
end PL01.Family
