import Family.YWall
/-! Strict line minimality and the exact two-equation characterization of the optimum. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {V : E} {Q : ℝ}

namespace Wall
variable (W : Wall G p ℓ e h Q η x V)
include W

lemma range : η ∈ Icc p 1 := by
  constructor
  · apply le_of_mul_le_mul_right _ W.start
    linarith only [W.energy,W.ad.pl x]
  apply le_of_mul_le_mul_right _ W.start
  linarith only [W.energy,G.descent W.ad.nn x]

lemma margin (H : Valid p ℓ) (he : 0≤e) (he' : e<1) :
    0<p*η*(1-e^2) := by
  have hp := H.hp
  have hx := hp.trans_le W.range.1
  have hv : 0<1-e^2 := by linarith only [mul_pos (sub_pos.mpr he') (show 0<1+e by positivity)]
  positivity

lemma positive_speed (H : Valid p ℓ) (he : 0≤e) (he' : e<1) : 0<‖V‖ := by
  have hm := W.margin H he he'
  have hx : 0 < ‖V‖^2 := by
    rw [W.speed,W.energy]
    have ha := pos_of_mul_pos_right ((mul_assoc p η (1-e^2)) ▸ hm) H.hp.le
    linarith only [mul_pos ha W.start]
  exact lt_of_le_of_ne (norm_nonneg V) (by intro hu;rw [← hu] at hx;norm_num at hx)

lemma strict (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (ht : t≠h) :
    G.f (x-h • V)<G.f (x-t • V) := by
  rw [W.value]
  apply lt_of_lt_of_le _ (W.line t)
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _
    (mul_pos (W.margin H he he') (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)))) W.start

lemma lower (H : Valid p ℓ) (he : 0≤e) (t : ℝ) :
    Q+p*η*(1-e^2)*(t-h)^2 ≤ factorSq p ℓ t e := by
  have ht := (step_iff G.g (h:=t) he).mpr (show Reading G.g t e x (x-t • V) from
    ⟨V,W.error.le,rfl⟩)
  have hu := (sharp H he t).1 G W.ad.pl W.ad.lower W.ad.nn x _ ht
  exact le_of_mul_le_mul_right ((W.line t).trans hu) W.start

lemma best (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (hh : 0<h)
    (hc : Q=factorSq p ℓ h e) : Best p ℓ e h := by
  refine ⟨hh,fun t => ?_⟩
  rw [← hc]
  exact (le_add_of_nonneg_right (mul_nonneg (W.margin H he he').le (sq_nonneg _))).trans
    (W.lower H he t)

end Wall

theorem Aligned.best {H : Interior p ℓ} (A : Aligned H e h z)
    (he : 0≤e) (he' : e<1) : Best p ℓ e h := by
  obtain ⟨G,x,v,W⟩ := A.wall he he'
  exact W.best H.valid he he' (zero_lt_one.trans A.step) rfl

theorem aligned_unique (H : Interior p ℓ) (he : 0≤e) (he' : e<1) :
    ∃! P : ℝ × ℝ, Aligned H e P.1 P.2 := by
  obtain ⟨h,_,z,_,A⟩ := aligned_exists H he he'
  refine ⟨(h,z),A,?_⟩
  rintro ⟨k,v⟩ (J : Aligned H e k v)
  have ht := (unique_best H.valid he he').unique (J.best he he') (A.best he he')
  subst k
  have hv := (critical_mono (familyAt H e h)).injOn J.pos.le A.pos.le (J.span.symm.trans A.span)
  rw [hv]

theorem best_iff_aligned (H : Interior p ℓ) (he : 0≤e) (he' : e<1) :
    Best p ℓ e h ↔ ∃ z∈Ioo 0 1, Aligned H e h z := by
  refine ⟨fun B => ?_,fun ⟨_,_,A⟩ => A.best he he'⟩
  obtain ⟨k,_,z,hz,A⟩ := aligned_exists H he he'
  have ht := (unique_best H.valid he he').unique (A.best he he') B
  exact ⟨z,hz,ht ▸ A⟩

end Relative
end PL01.Family
