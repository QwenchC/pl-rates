import Papers.AngularSite
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}

lemma low_cross (U : Inside κ 0 v) (hd : 0<δ)
    (he : cos (angle κ 0 v)≤targetCos ξ δ (stepAt κ 0 v)) :
    ∃ u∈Ioc 0 v, ξ<stepAt κ 0 u ∧ cos (angle κ 0 u)=targetCos ξ δ (stepAt κ 0 u) := by
  have hc : ContinuousOn (fun x => targetCos ξ δ (1+lowD κ x)) (Icc 0 v) :=
    (target_cont _ hd).comp_continuousOn
      (continuousOn_const.add ((lowD_cont κ).mono (Icc_subset_Icc_right U.edge)))
  have ha : ContinuousOn (fun x => cos (angle κ 0 x)) (Icc 0 v) := by unfold angle;fun_prop
  have h0 : targetCos ξ δ (1+lowD κ 0)<cos (angle κ 0 0) := by
    rw [angle_start,arctan_zero,cos_zero]
    exact (target_between hd _ _).2
  have hv : 1+lowD κ v=stepAt κ 0 v := by rw [← small_step κ U.pos U.edge,add_sub_cancel]
  rw [← hv] at he
  obtain ⟨u,hu,h⟩ := meet hc ha U.pos.le h0.le he
  have hu' : 0<u := hu.1.lt_of_ne (by intro hy;subst u;exact h0.ne h)
  have B : Inside κ 0 u := ⟨le_rfl,hu',hu.2.trans U.edge⟩
  change targetCos ξ δ (1+lowD κ u)=_ at h
  rw [← small_step κ hu' B.edge,add_sub_cancel] at h
  have hp := B.cos_pos.trans_eq h.symm
  rw [targetCos,lt_div_iff₀ (rad_pos hd _ _),zero_mul] at hp
  exact ⟨u,⟨hu',hu.2⟩,sub_pos.mp hp,h.symm⟩

lemma early (H : Interior p ℓ) (A : Fit H e h 0 v) (he : 0≤e) (he' : e<1) :
    h∈Ioo 1 (stop (param H) e) := by
  obtain ⟨hu,hb,ht⟩ := (site H he he' (le_refl 0)).spec he he'
  have hv := show v ∈ Ioc 0 (root (param H) 0) from ⟨A.arc.later,A.arc.edge⟩
  have h0 : bill (param H) 0 e v≤0 := by rw [bill,A.time];exact sub_nonpos.mpr A.enough
  have H1 := ((bill_mono _ (le_refl (0:ℝ)) he).le_iff_le hv hu).mp (h0.trans_eq hb.symm)
  have H2 := (step_mono _ (le_refl (0:ℝ))).monotoneOn hv hu H1
  rw [A.time,ht] at H2
  exact ⟨(short_card A.arc).moves.trans_eq A.time,
    H2.trans_lt (steps_mem H he he' (le_refl 0)).2⟩

lemma early_fit (H : Interior p ℓ) (hd : 0<δ) (hg : rad ξ δ 1<1)
    (A : Fit H (err ξ δ h) h 0 v)
    (ha : cos (angle (param H) 0 v)≤targetCos ξ δ h) :
    ∃ k u, k∈Ioo 1 (stop (param H) (err ξ δ k)) ∧ Fit H (err ξ δ k) k 0 u ∧
      cos (angle (param H) 0 u+arctan 0)=targetCos ξ δ k := by
  rw [← A.time] at ha
  obtain ⟨u,hu,hp,hx⟩ := low_cross A.arc hd ha
  have U : Inside (param H) 0 u := ⟨le_rfl,hu.1,hu.2.trans A.arc.edge⟩
  let k := stepAt (param H) 0 u
  have hk := (short_card U).moves
  have hs : k≤h := ((step_mono _ (le_refl (0:ℝ))).monotoneOn
    ⟨hu.1,U.edge⟩ ⟨A.arc.later,A.arc.edge⟩ hu.2).trans_eq A.time
  have he := (err_pos ξ hd hk.le).le
  have hb : bill (param H) 0 0 u≤bill (param H) 0 0 v :=
    (bill_mono _ (le_refl (0:ℝ)) (le_refl 0)).monotoneOn
      ⟨hu.1,U.edge⟩ ⟨A.arc.later,A.arc.edge⟩ hu.2
  simp only [bill,mul_zero,add_zero] at hb
  have hy := A.enough
  rw [radius_err _ _ (hk.le.trans hs)] at hy
  have T : Fit H (err ξ δ k) k 0 u := by
    refine ⟨U,rfl,?_,.inl rfl⟩
    rw [radius_err _ _ hk.le]
    linarith only [hy,hb,rad_mono δ hp.le hs]
  exact ⟨k,u,early H T he (err_lt hg hk.le),T,by simpa only [arctan_zero,add_zero] using hx⟩

end Relative.Angular
end PL01.Family
