import Papers.QuartzMotion
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Upper.Data} {r : Bool} {a b t u v : ℝ}
namespace Reference
variable (H : Y.Good)
include H

lemma continuity (r : Bool) (a : ℝ) :
    let A := fixed Y r a
    ContinuousAt (fun t => (A t).A) 0 ∧ ContinuousAt (fun t => (A t).H) 0 ∧
      ContinuousAt (fun t => (A t).L0) 0 := by
  let A := fixed Y r a
  have h₀ : (A 0).Good := (near H r a).self_of_nhds
  have hu : ContinuousAt (fun t => (A t).X) 0 := (dLoc Y r).continuousAt
  have hm : ContinuousAt (fun t => (A t).V) 0 := by
    change ContinuousAt (mass Y r a) 0
    have hd := (dDist Y r).continuousAt
    unfold mass;fun_prop
  have hy : ContinuousAt (fun t => (A t).y) 0 := by
    change ContinuousAt (fun t => Y.B*√(1-(Y.e*(A t).X/Y.B)*(Y.e*(A t).X/Y.B))) 0
    fun_prop
  have hk : ContinuousAt (fun t => (A t).k) 0 :=
    ((hu.const_mul (Y.e*Y.e)).const_sub 1).div hy h₀.y.ne'
  have he : ContinuousAt (fun t => (A t).e) 0 := continuousAt_const
  have hw : ContinuousAt (fun t => (A t).W0) 0 :=
    continuousAt_const.div (((he.mul he).add (hk.mul hk)).sqrt) (one_div_pos.mp h₀.W0).ne'
  refine ⟨continuousAt_const.div hw h₀.W0.ne',?_,?_⟩
  · exact (hw.const_mul (Y.e*Y.e*Y.e)).mul hm
  change ContinuousAt (fun t => (A t).L0) _
  unfold Arc.L0
  fun_prop

lemma series_near (G : (start Y).Series) (r : Bool) (a : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ),(fixed Y r a t).Series := by
  obtain ⟨ha,hh,_⟩ := continuity H r a
  have h₀ : (fixed Y r a 0).Series := by rw [fixed_zero];exact G
  filter_upwards [ha.abs.eventually_lt continuousAt_const h₀.hA,
    hh.abs.eventually_lt continuousAt_const h₀.hH] with t h₁ h₂
  exact ⟨h₁,h₂,G.hG,G.hJ⟩

lemma small_near (G : (start Y).Small) (r : Bool) (a : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ),(fixed Y r a t).Small := by
  have h₀ : (fixed Y r a 0).Small := by rw [fixed_zero];exact G
  have hp := (near H r a).self_of_nhds
  let f := fun t => Y.e/(fixed Y r a t).L0
  let g := fun t => (f t-Y.e*Y.B)/(1+Y.e*Y.B*f t)
  have hf : ContinuousAt f 0 := continuousAt_const.div (continuity H r a).2.2 hp.L0.ne'
  have hh : 0<f 0 := div_pos H.pos hp.L0
  have he : 0<1+Y.e*Y.B*f 0 := add_pos one_pos (mul_pos H.eb hh)
  have hg : ContinuousAt g 0 :=
    (hf.sub_const _).div ((hf.const_mul _).const_add _) he.ne'
  have hi : |g 0|<1 := by
    have h := h₀.tilt
    rw [hp.stride] at h
    exact h
  filter_upwards [near H r a,hg.abs.eventually_lt continuousAt_const hi] with t ht h
  exact ⟨G.alpha,by rw [ht.stride];exact h⟩
end Reference

end PL01.Family.TwoQuery.Slate.Motion.High
