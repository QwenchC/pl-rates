import Papers.VaryingRoot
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

lemma reach_turn (H : Interior p ℓ) (hd : 0<δ) (hg : rad ξ δ 1<1) :
    ∃ h z, Direct.Site H (err ξ δ h) z h ∧
      crossingCos (familyAt H (err ξ δ h) h) z≤targetCos ξ δ h ∧
      (z=0 ∨ crossingCos (familyAt H (err ξ δ h) h) z=targetCos ξ δ h) := by
  let K h := familyAt H (err ξ δ h) h
  let f h := offset p ℓ (err ξ δ h) h
  have he : ∀ h∈Icc (1:ℝ) 2,err ξ δ h∈Ico 0 1 :=
    fun _ hh => ⟨(err_pos _ hd hh.1).le,err_lt hg hh.1⟩
  have T : Track K (Icc 1 2) := track H (err_cont ξ δ) he (fun _ h => h.1)
  have hc : ContinuousOn f (Icc 1 2) := offset_varies H (err_cont ξ δ) he (fun _ h => h.1)
  obtain ⟨b,hb,hq⟩ := eventual ξ hd
  have ha : f 1≤critical (K 1) 0 := by
    rw [show f 1=0 from offset_at_one (delay_shift H (err_pos _ hd le_rfl).le (err_lt hg le_rfl) le_rfl)]
    exact (critical_pos _ le_rfl).le
  have hu : critical (K 2) b≤f 2 :=
    (critical_lt_one _ hb.le).le.trans
      (offset_at_two (delay_shift H (err_pos _ hd one_le_two).le (err_lt hg one_le_two) one_le_two))
  obtain ⟨s,t,hst,hi,hs,ht,hr⟩ := traversal hc (T.span_at le_rfl) (T.span_at hb.le)
    one_le_two ha hu (fun h _ => critical_mono (K h) (le_refl (0:ℝ)) hb.le hb)
  have site' (h : ℝ) (hh : h∈Icc s t) (z : ℝ) (hz : 0≤z) (hn : f h=critical (K h) z) :
      Direct.Site H (err ξ δ h) z h :=
    ⟨hz,span_gt H (he h (hi hh)).1 (he h (hi hh)).2 (hi hh).1 hz hn,hn⟩
  have hs' := left_mem_Icc.mpr hst
  have ht' := right_mem_Icc.mpr hst
  rcases le_total (crossingCos (K s) 0) (targetCos ξ δ s) with h|h
  · exact ⟨s,0,site' _ hs' _ le_rfl hs,h,.inl rfl⟩
  obtain ⟨Z,hz,hz'⟩ := Strip.follow (T.mono hi) hb.le (hc.mono hi) hr
  have h0 : Z s=0 := (critical_mono (K s)).injOn (hz' s hs').1.1 (le_refl (0:ℝ))
    ((hz' s hs').2.trans hs)
  have h1 : Z t=b := (critical_mono (K t)).injOn (hz' t ht').1.1 hb.le
    ((hz' t ht').2.trans ht)
  have hl := (T.mono hi).turn hz fun x hx => (hz' x hx).1.1
  rw [← h0] at h
  have hx := hq t (hi ht') (K t)
  rw [← h1] at hx
  obtain ⟨x,hx',hx''⟩ := meet (target_cont ξ hd).continuousOn hl hst h hx.le
  exact ⟨x,Z x,site' x hx' _ (hz' x hx').1.1 (hz' x hx').2.symm,hx''.ge,.inr hx''.symm⟩

end Relative.Angular
end PL01.Family
