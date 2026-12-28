import Papers.LichenStage
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}
namespace Stage
variable (v : Stage r F X)
include v

lemma wall_cont (D : Mat N) : ContinuousOn (r.wall F X D) (Icc (0:ℝ) r.h) := by
  have hc : ContinuousOn (fun t => (r.step t).t) (Icc (0:ℝ) r.h) :=
    fun t _ => (Profile.Good.time_d t).continuousAt.continuousWithinAt
  have hu := hc.div_const r.last.t
  have hx : ContinuousOn (r.point F X D) (Icc (0:ℝ) r.h) :=
    ContinuousOn.comp (v.trial D).lc hu (fun _ h => v.time h)
  exact ((continuousOn_const.add (continuousOn_const.inner hx)).sub
    (continuousOn_const.mul (continuousOn_const.sub (hu.pow 2)))).div_const r.δ

lemma rate (D : Mat N) (hx : x ∈ Icc (0:ℝ) r.h) :
    r.δ*r.ω*r.a*r.wall F X D x ≤
      Saddle.rate (vectors F D) r.M r.δ (Star.high r.δ F D r.p.val) (Fair.gapsAt r.p.val F D)
        r.last.t (Fair.traceX r.p.val r.δ F X D) r.I r.B x := by
  have hc (i : Ix N) : 0 ≤ r.tangent i := by
    by_cases he : i ∈ r.I
    · exact (v.data.segment.dir _ he).le
    exact (v.data.segment.axis.reg.absent he).ge
  rw [mul_assoc]
  have he := (mul_pos v.data.dp v.data.speed).le.trans (v.data.weight hx)
  refine mul_le_mul (v.data.weight hx) ?_
    (mul_nonneg v.data.ap.le (v.slack_nn D hx r.p)) he
  exact Finset.single_le_sum (f:=fun i => r.tangent i*r.extra F X D x i)
    (fun j _ => mul_nonneg (hc j) (v.slack_nn D hx j)) (Finset.mem_univ _)

lemma integral (D : Mat N) (g : ℝ → ℝ)
    (hg : ∀ t ∈ Icc (0:ℝ) r.h,HasDerivAt g (r.wall F X D t) t)
    (hx : x ∈ Icc (0:ℝ) r.h) (hy : y ∈ Icc (0:ℝ) r.h) (he : x ≤ y) :
    r.rate*(r.δ*r.ω*r.a)*(g y-g x) ≤ r.tax F D := by
  have h := v.data.arc.progress (v.trial D) (Z:=0) (c:=0) le_rfl (by simp)
    (fun t ht => (hg t ht).const_mul (r.δ*r.ω*r.a)) (fun _ ht => v.rate D ht) hx hy he
  change r.book F X D 0 0 x-_ ≤ r.book F X D 0 0 y-_ at h
  linarith only [mul_le_mul_of_nonneg_left h v.data.rp.le,
    mul_nonneg v.data.rp.le (v.nonneg D hx),v.bound D hy]

lemma sample (D H : Mat N) (hx : x ∈ Icc (0:ℝ) r.h)
    (hy : y ∈ Icc (0:ℝ) r.h) (he : y-x=r.h/4) :
    ∃ z ∈ Icc x y,r.wall F X D z+r.wall F X H z ≤ 4*r.joint F D H/(r.rate*r.δ*r.ω*r.a*r.h) := by
  have hp := v.data.pos
  have ha := v.data.ap
  have hw := v.data.speed
  have hd := v.data.dp
  have hr := v.data.rp
  have hxy : x ≤ y := by linarith only [he,hp]
  have hs := Icc_subset_Icc hx.1 hy.2
  obtain ⟨f,hf⟩ := Fair.primitive hp.le (v.wall_cont D)
  obtain ⟨g,hg⟩ := Fair.primitive hp.le (v.wall_cont H)
  obtain ⟨z,hz,h⟩ := Fair.average_pair (f:=r.wall F X D) (g:=r.wall F X H)
    (((v.wall_cont D).add (v.wall_cont H)).mono hs) hxy
    (fun _ h => hf _ (hs h)) (fun _ h => hg _ (hs h))
  refine ⟨z,hz,(le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [he] at h
  unfold Profile.joint
  linarith only [v.integral D f hf hx hy hxy,v.integral H g hg hx hy hxy,
    mul_le_mul_of_nonneg_left h (show 0 ≤ r.rate*(r.δ*r.ω*r.a) by positivity)]
end Stage

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
