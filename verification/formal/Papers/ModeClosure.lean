import Papers.ModeMin
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

namespace Split
variable (T : A.Update β x y) (H : A.Data p ℓ)
include T H

theorem follow (hb : 0<β) :
    ∃ f : ℝ → E,Tendsto f (𝓝[>] β) (𝓝 y) ∧ ∀ r>β,A.Update r x (f r) := by
  choose! u hu using fun r (hr : β<r) => exists_update T H hr.le (hb.trans hr)
  refine ⟨u,Metric.tendsto_nhds.mpr ?_,hu⟩
  intro ε he
  have h : Tendsto (fun r => (r-β)*‖y-x‖^2) (𝓝[>] β) (𝓝 0) := by
    have e : ContinuousAt (fun r => (r-β)*‖y-x‖^2) β := by fun_prop
    simpa using e.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi β))
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds (mul_pos hb (sq_pos_of_pos he)))]
    with r hr hp
  have hq := lt_of_mul_lt_mul_left ((near T H (le_of_lt hr) (hu r hr)).trans_lt hp) hb.le
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 he.le hq

end Split

namespace Transfer
theorem upper_closed {d : ℝ → ℝ} {c : ℝ} (hb : 0<β)
    (h : Tendsto d (𝓝[>] β) (𝓝 c)) (H : ∀ᶠ r in 𝓝[>] β, Upper p ℓ r (d r)) :
    Upper p ℓ β c := by
  intro E i1 i2 i3 A HA x y T
  obtain ⟨f,hf,hu⟩ := Split.follow T HA hb
  have e := ((h.pow 2).mul_const (A.F x)).sub ((A.f.grad y).continuousAt.tendsto.comp hf)
  have q := HA.closed.mem_of_tendsto (hf.prodMk_nhds e) (by
    filter_upwards [H,self_mem_nhdsWithin] with r hr hv
    have hk := hr E A HA x (f r) (hu r hv)
    refine ⟨(hu r hv).2.1,?_⟩
    change A.r (f r)≤d r^2*A.F x-A.f.f (f r)
    unfold Split.F at hk ⊢
    linarith only [hk])
  have hh : A.r y≤c^2*A.F x-A.f.f y := q.2
  change A.f.f y+A.r y≤c^2*A.F x
  linarith only [hh]
end Transfer
end PL01.Family.PG
