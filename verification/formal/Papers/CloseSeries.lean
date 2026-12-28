import Papers.ClosePiece
/-! No increase in the number of pieces when the common relaxation is removed. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain pick ultralimit)
open scoped Classical
variable {F : Ultrafilter ℝ} {D : ℝ → ℝ → E} {A : E × ℝ} {S R : ℝ → ℝ}
variable [FiniteDimensional ℝ E]
namespace Closing
variable (C : Closing P F D X)
include C

lemma chain (k : ℕ) (w : Window P.T F S R)
    (hs : Tendsto S F (𝓝 s)) (ht : Tendsto R F (𝓝 t))
    (h : ∀ᶠ r in (F:Filter ℝ), Chain (Piece P (D r) r) k (S r) (R r)) :
    Chain (Piece P X 0) k s t := by
  induction k generalizing S R s t with
  | zero => exact tendsto_nhds_unique hs (ht.congr' (h.mono fun _ e => Eq.symm e))
  | succ k ih =>
    simp only [Chain] at h
    rw [Chain]
    rcases Ultrafilter.eventually_or.mp h with he|he
    · exact .inl (tendsto_nhds_unique hs (ht.congr' (he.mono fun _ e => e.symm)))
    obtain ⟨A,ha⟩ := pick he
    obtain ⟨B,hb⟩ := pick ha
    have wm : Window P.T F A B := (w.and hb).mono fun _ z =>
      ⟨z.1.1.trans z.2.1,z.2.2.1,z.2.2.2.1.trans z.1.2.2⟩
    have wl : Window P.T F S A := (w.and hb).mono fun _ z =>
      ⟨z.1.1,z.2.1,z.2.2.1.trans (z.2.2.2.1.trans z.1.2.2)⟩
    have wr : Window P.T F B R := (w.and hb).mono fun _ z =>
      ⟨(z.1.1.trans z.2.1).trans z.2.2.1,z.2.2.2.1,z.1.2.2⟩
    have hu := ultralimit (F:=F) (f:=A) isCompact_Icc wm.start
    have hv := ultralimit (F:=F) (f:=B) isCompact_Icc wm.stop
    exact .inr ⟨_,_,le_of_tendsto_of_tendsto hs hu (hb.mono fun _ z => z.1),
      le_of_tendsto_of_tendsto hu hv (hb.mono fun _ z => z.2.1),
      le_of_tendsto_of_tendsto hv ht (hb.mono fun _ z => z.2.2.1),
      ih wl hs hu (hb.mono fun _ z => z.2.2.2.1),
      C.piece wm hu hv (hb.mono fun _ z => z.2.2.2.2.1),
      ih wr hv ht (hb.mono fun _ z => z.2.2.2.2.2)⟩

lemma series (h : ∀ᶠ r in (F:Filter ℝ), Series P (D r) r) : Series P X 0 := by
  unfold Series at h
  obtain ⟨A,ha⟩ := pick h
  have wi := ha.mono fun _ e => e.1
  have ht := ultralimit (F:=F) (f:=A) isCompact_Icc wi
  have hl : Window P.T F (fun _ => 0) A := wi.mono fun _ e => ⟨le_rfl,e.1,e.2⟩
  have hr : Window P.T F A (fun _ => P.T) := wi.mono fun _ e => ⟨e.1,e.2,le_rfl⟩
  refine ⟨_,isClosed_Icc.mem_of_tendsto ht wi,?_,
    C.chain _ hr ht tendsto_const_nhds (ha.mono fun _ e => e.2.2)⟩
  intro u hu
  obtain ⟨B,_,hi,hz⟩ := C.at_time hl tendsto_const_nhds ht hu
  have hx := C.moving wi ht
  have h0 := tendsto_const_nhds (f:=(F:Filter ℝ)) (x:=P.x)
  exact tendsto_nhds_unique (((hz.sub h0).norm).add (hx.sub hz).norm)
    ((hx.sub h0).norm.congr' ((ha.and hi).mono fun _ z => Eq.symm (z.1.2.1 _ z.2)))
end Closing

theorem unrelaxed (h : P.Route X 0) (hlt : ‖P.y-P.x‖ < P.T) :
    ∃ Y, P.Route Y 0 ∧ Series P Y 0 := by
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hf : (F:Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have ht : Tendsto id F (𝓝 (0:ℝ)) := tendsto_id.mono_left (hf.trans nhdsWithin_le_nhds)
  have ho : ∀ᶠ r in (F:Filter ℝ), 0 < r := hf self_mem_nhdsWithin
  obtain ⟨D,hd⟩ := pick (ho.mono fun _ e => relaxed h e hlt)
  obtain ⟨X,C⟩ := close_up ht (hd.mono fun _ e => e.1)
  exact ⟨X,C.route,C.series (hd.mono fun _ e => e.2)⟩

end PL01.Family.Interp.Billiard
