import Papers.TraceChord
/-! Every internal level has two (possibly identical) outer ends. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
namespace Trace
variable (H : Trace P δ)

lemma time_lt (hs : s ∈ H.J) : H.τ s < P.T := by
  have hs' := H.incl hs
  by_contra! hx
  have he := le_antisymm (H.range hs').2 hx
  have hh (i : ι) : H.β i H.S=H.β i s := by
    have ha := (H.law _ hs' _ H.last hs.2.le).active i
    change (δ-P.slack i (H.τ s) (H.X (H.τ s))-(H.K+P.a*P.T)*(H.τ H.S-H.τ s))*
      (H.β i H.S-H.β i s) ≤ 0 at ha
    rw [H.τT,he,sub_self,mul_zero,sub_zero] at ha
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right ha
      (sub_pos.mpr (H.slackT i)))) (H.rises i hs' H.last hs.2.le)
  have hb : H.B H.S=H.B s := Finset.sum_congr rfl fun i _ => hh i
  linarith [H.pay H.last,H.pay hs',H.τT,hs.2]

lemma fiber (hs : s ∈ H.J) :
    ∃ u ∈ H.J, ∃ v ∈ H.J, u ≤ s ∧ s ≤ v ∧ H.τ u=H.τ s ∧ H.τ v=H.τ s ∧
    (∀ t ∈ Ico (0:ℝ) u, H.τ t<H.τ u) ∧ (∀ t ∈ Ioc v H.S, H.τ v<H.τ t) := by
  let A := {t ∈ H.I | H.τ t=H.τ s}
  have hk : IsCompact A := (show IsCompact H.I from isCompact_Icc).of_isClosed_subset
    (isClosed_Icc.isClosed_eq H.ct continuousOn_const) (fun _ h => h.1)
  have hn : s ∈ A := ⟨H.incl hs,rfl⟩
  have j (t : ℝ) (ht : t ∈ A) : t ∈ H.J := by
    have ht' := ht.2
    exact ⟨ht.1.1.lt_of_ne (by rintro rfl;linarith [H.τ0,H.positive_time hs]),
      ht.1.2.lt_of_ne (by rintro he;rw [he,H.τT] at ht';linarith [H.time_lt hs])⟩
  obtain ⟨u,hu,hu'⟩ := hk.exists_isMinOn ⟨s,hn⟩ continuousOn_id
  obtain ⟨v,hv,hv'⟩ := hk.exists_isMaxOn ⟨s,hn⟩ continuousOn_id
  refine ⟨u,j u hu,v,j v hv,hu' hn,hv' hn,hu.2,hv.2,?_,?_⟩
  · intro r hr
    have hr' : r ∈ H.I := ⟨hr.1,hr.2.le.trans hu.1.2⟩
    exact (H.increasing hr' hu.1 hr.2.le).lt_of_ne (fun e =>
      hr.2.not_ge (hu' (show r ∈ A from ⟨hr',e.trans hu.2⟩)))
  intro r hr
  have hr' : r ∈ H.I := ⟨hv.1.1.trans hr.1.le,hr.2⟩
  exact (H.increasing hv.1 hr' hr.1.le).lt_of_ne (fun e =>
    hr.1.not_ge (hv' (show r ∈ A from ⟨hr',e.symm.trans hv.2⟩)))

lemma at_open {D : Type*} [TopologicalSpace D] {f : ℝ → D}
    (h : ContinuousOn f H.I) (hs : s ∈ H.J) : ContinuousAt f s :=
  (h s (H.incl hs)).continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) H.incl)

end Trace

end PL01.Family.Interp.Billiard
