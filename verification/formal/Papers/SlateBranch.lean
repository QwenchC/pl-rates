import Papers.SlateFixed
open Filter Set Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E} {u v : E}
variable {z t : ℂ} {R : ℝ}

structure Tube (F : ℂ → E → E) : Prop where
  small : ∀ z, ‖z‖≤1 → ∀ x,‖x‖≤1 → ‖F z x‖≤1/8
  diff : ∀ {p : ℂ → ℂ} {g : ℂ → E} {t : ℂ}, ‖p t‖≤1 → ‖g t‖≤1 →
    DifferentiableAt ℂ p t → DifferentiableAt ℂ g t →
    DifferentiableAt ℂ (fun u => F (p u) (g u)) t

def solution (F : ℂ → E → E) (z : ℂ) := Shrink.solve (F z)
namespace Tube
variable {F : ℂ → E → E} (H : Tube F)
include H
lemma shrink (hz : ‖z‖≤1) : Shrink (F z) :=
  ⟨H.small _ hz,fun hx hd => H.diff (p:=fun _ => z) hz hx (differentiableAt_const _) hd⟩

variable [CompleteSpace E]
lemma bound (hz : ‖z‖≤1) : ‖solution F z‖≤1/8 := (H.shrink hz).tight
lemma eq (hz : ‖z‖≤1) : F z (solution F z)=solution F z := (H.shrink hz).solved.2
lemma approx (hz : ‖z‖≤1) (n : ℕ) : DifferentiableAt ℂ (fun w => (F w)^[n] 0) z := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply] using
      (differentiableAt_const (𝕜:=ℂ) (x:=z) (0:E))
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact H.diff (p:=fun y => y) (g:=fun w => (F w)^[n] 0) hz
      (((H.shrink hz).iterate n).1.trans (by norm_num)) differentiableAt_id ih
lemma limit : TendstoUniformlyOn (fun n z => (F z)^[n] 0) (solution F)
    atTop (ball (0:ℂ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn z hz
  exact (((H.shrink (mem_ball_zero_iff.mp hz).le).iterate n).2).trans_lt hn
lemma holomorphic : DifferentiableOn ℂ (solution F) (ball (0:ℂ) 1) := by
  apply H.limit.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
  exact Eventually.of_forall fun n z hz =>
    (H.approx (mem_ball_zero_iff.mp hz).le n).differentiableWithinAt
lemma analytic (hz : ‖z‖<1) : AnalyticAt ℂ (solution F) z :=
  H.holomorphic.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
lemma closed {S : Set E} (hz : ‖z‖≤1) (hs : IsClosed S) (ho : 0∈S)
    (hp : ∀ u∈S,‖u‖≤1 → F z u∈S) : solution F z∈S := by
  have hl : Tendsto (fun n => (F z)^[n] 0) atTop (𝓝 (solution F z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (g:=fun n => (1/2:ℝ)^n) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    intro n;rw [dist_comm];exact ((H.shrink hz).iterate n).2
  apply hs.mem_of_tendsto hl
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact ho
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hp _ ih (((H.shrink hz).iterate n).1.trans (by norm_num))
end Tube

end PL01.Family.TwoQuery.Slate
