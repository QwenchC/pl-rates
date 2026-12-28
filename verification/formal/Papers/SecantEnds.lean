import Papers.FiberSides
/-! Cluster velocities on either side optimize the length price and satisfy
the corresponding one-sided contact inequalities. -/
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

variable [ProperSpace E]

lemma cluster {F : Ultrafilter ℝ} {f g : ℝ → ℝ} (hs : s ∈ H.J)
    (hf : Tendsto f (F:Filter ℝ) (𝓝 s)) (hg : Tendsto g (F:Filter ℝ) (𝓝 s))
    (he : ∀ᶠ t in (F:Filter ℝ), f t ∈ H.I ∧ g t ∈ H.I ∧ f t ≤ g t ∧ H.τ (f t)<H.τ (g t)) :
    ∃ z, Wins (H.U s) z ∧ Tendsto (fun t => H.speed (f t) (g t)) (F:Filter ℝ) (𝓝 z) := by
  let v := fun t => H.speed (f t) (g t)
  have hn : ∀ᶠ t in (F:Filter ℝ), ‖v t‖ ≤ 1 := he.mono fun t h =>
    H.speed_norm h.1 h.2.1 h.2.2.1 h.2.2.2
  have ht := Arcs.ultralimit (F:=F) (f:=v) (isCompact_closedBall (0:E) 1)
    (by simpa only [mem_closedBall,dist_zero_right] using hn)
  have hu := (H.at_open H.cu hs).tendsto.comp hf
  have hb := (H.at_open H.cb hs).tendsto
  refine ⟨_,wins_iff.mpr ⟨le_of_tendsto ht.norm hn,?_⟩,ht⟩
  intro y hy
  have hl := (hu.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=y))).sub_const ‖y‖
  have hr := ((hu.inner (𝕜:=ℝ) ht).sub ht.norm).add
    (((hb.comp hg).sub (hb.comp hf)).const_mul (2*H.K))
  rw [sub_self,mul_zero,add_zero] at hr
  exact le_of_tendsto_of_tendsto hl hr (he.mono fun t h =>
    H.trade h.1 h.2.1 h.2.2.1 h.2.2.2 hy)

lemma before (hs : s ∈ H.J) (h : ∀ t ∈ Ico (0:ℝ) s, H.τ t<H.τ s) :
    ∃ z, Wins (H.U s) z ∧ ∀ i, H.G i s=0 → P.a*H.τ s ≤ ⟪H.N i s,z⟫ := by
  let F := Ultrafilter.of (𝓝[<] s)
  have hf : Tendsto id (F:Filter ℝ) (𝓝 s) :=
    tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
  have he : ∀ᶠ t in (F:Filter ℝ), t ∈ H.I ∧ t ≤ s ∧ H.τ t<H.τ s := by
    filter_upwards [(Ultrafilter.of_le (𝓝[<] s)) (Ioo_mem_nhdsLT hs.1)] with t ht
    exact ⟨⟨ht.1.le,ht.2.le.trans hs.2.le⟩,ht.2.le,h _ ⟨ht.1.le,ht.2⟩⟩
  obtain ⟨z,hz,hv⟩ := H.cluster hs hf (tendsto_const_nhds (x:=s))
    (he.mono fun t hh => ⟨hh.1,H.incl hs,hh.2⟩)
  refine ⟨z,hz,?_⟩
  intro i hi
  have hl := ((((H.at_open H.ct hs).tendsto.comp hf).const_add (H.τ s)).const_mul P.a).div_const 2
  rw [show P.a*(H.τ s+H.τ s)/2=P.a*H.τ s by ring] at hl
  exact le_of_tendsto_of_tendsto hl ((tendsto_const_nhds (x:=H.N i s)).inner (𝕜:=ℝ) hv)
    (he.mono fun t hh => H.speed_left hh.1 hh.2.2 i hi)

lemma after (hs : s ∈ H.J) (h : ∀ t ∈ Ioc s H.S, H.τ s<H.τ t) :
    ∃ z, Wins (H.U s) z ∧ ∀ i, H.G i s=0 → ⟪H.N i s,z⟫ ≤ P.a*H.τ s := by
  let F := Ultrafilter.of (𝓝[>] s)
  have hf : Tendsto id (F:Filter ℝ) (𝓝 s) :=
    tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
  have he : ∀ᶠ t in (F:Filter ℝ), t ∈ H.I ∧ s ≤ t ∧ H.τ s<H.τ t := by
    filter_upwards [(Ultrafilter.of_le (𝓝[>] s)) (Ioo_mem_nhdsGT hs.2)] with t ht
    exact ⟨⟨hs.1.le.trans ht.1.le,ht.2.le⟩,ht.1.le,h _ ⟨ht.1,ht.2.le⟩⟩
  obtain ⟨z,hz,hv⟩ := H.cluster hs (tendsto_const_nhds (x:=s)) hf
    (he.mono fun t hh => ⟨H.incl hs,hh.1,hh.2⟩)
  refine ⟨z,hz,?_⟩
  intro i hi
  have hr := ((((H.at_open H.ct hs).tendsto.comp hf).add_const (H.τ s)).const_mul P.a).div_const 2
  rw [show P.a*(H.τ s+H.τ s)/2=P.a*H.τ s by ring] at hr
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=H.N i s)).inner (𝕜:=ℝ) hv) hr
    (he.mono fun t hh => H.speed_right hh.1 hh.2.2 i hi)

end Trace

end PL01.Family.Interp.Billiard
