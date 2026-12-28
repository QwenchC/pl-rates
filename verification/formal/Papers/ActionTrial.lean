import Papers.ActionWork
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

lemma right_id : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
lemma right_pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin

namespace Model
variable (B : Model E p ℓ β)
structure Trial (x : E) (l u : ℝ) (Z H : ℝ → E) (r : ℝ) : Prop where
  base : x∈B.D
  hl : 0<l
  hu : 0≤u
  back : ∀ᶠ h in 𝓝[>] 0, B.Back l u h x (Z h) (H h) ∧ h*l≤1/2 ∧ ‖Z h‖≤r


variable {Z H : ℝ → E}
namespace Trial
variable {B} (T : B.Trial x l u Z H r)
include T

lemma work : ∀ᶠ h in 𝓝[>] 0,
    ‖x-Z h‖+‖x-Z h‖^2/(4*l)/h ≤ B.F x-B.F (Z h)+toll l u r*h := by
  filter_upwards [T.back,right_pos] with h ht h0
  exact ht.1.work T.base T.hl T.hu h0 ht.2.1 ht.2.2

lemma close : ∀ᶠ h in 𝓝[>] 0, B.F (Z h)+‖Z h-x‖≤B.F x+toll l u r*h := by
  filter_upwards [T.work,right_pos] with h ht h0
  have := T.hl
  rw [norm_sub_rev (Z h)]
  linarith only [ht,show 0≤‖x-Z h‖^2/(4*l)/h by positivity]

lemma pos_limit : Tendsto Z (𝓝[>] 0) (𝓝 x) := by
  have hv : Tendsto (fun h : ℝ => (B.F x+toll l u r*h)*(4*l)*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (((tendsto_const_nhds (x:=B.F x)).add
      (right_id.const_mul (toll l u r))).mul_const (4*l)).mul right_id
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [T.back,T.work,right_pos,hv.eventually (gt_mem_nhds (sq_pos_of_pos hd))]
    with h ha hw hp hq
  have h1 : ‖x-Z h‖^2/(4*l)/h≤B.F x+toll l u r*h :=
    by linarith only [hw,norm_nonneg (x-Z h),B.nn _ ha.1.dom]
  have := T.hl
  rw [div_le_iff₀ hp,div_le_iff₀ (by positivity)] at h1
  rw [dist_eq_norm_sub,norm_sub_rev]
  nlinarith only [h1,hq,norm_nonneg (x-Z h),hd]

lemma value_limit : Tendsto (fun h => B.F (Z h)) (𝓝[>] 0) (𝓝 (B.F x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h1 : (x,a)∈{u : E × ℝ | u.1∈B.D ∧ B.F u.1≤u.2}ᶜ := fun h => ha.not_ge h.2
    have hv := T.pos_limit.prodMk_nhds (tendsto_const_nhds (x:=a))
    filter_upwards [T.back,hv.eventually (B.closed.isOpen_compl.mem_nhds h1)] with h hb hc
    exact lt_of_not_ge (fun hh => hc ⟨hb.1.dom,hh⟩)
  intro a ha
  have h1 : Tendsto (fun h => B.F x+toll l u r*h) (𝓝[>] 0) (𝓝 (B.F x)) := by
    simpa using (right_id.const_mul (toll l u r)).const_add (B.F x)
  filter_upwards [T.close,h1.eventually (gt_mem_nhds ha)] with h hb hc
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hb.trans_lt hc)

lemma square_limit : Tendsto (fun h => ‖x-Z h‖^2/h) (𝓝[>] 0) (𝓝 0) := by
  have hv : Tendsto (fun h => 4*l*(B.F x-B.F (Z h)+toll l u r*h)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((T.value_limit.const_sub (B.F x)).add
      (right_id.const_mul (toll l u r))).const_mul (4*l)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [right_pos] with h hh using div_nonneg (sq_nonneg _) hh.le
  filter_upwards [T.work,right_pos] with h hw hh
  have := T.hl
  have h1 := (le_add_of_nonneg_left (norm_nonneg (x-Z h))).trans hw
  rw [div_le_iff₀ hh,div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ hh]
  linarith only [h1]
end Trial
end Model
end PL01.Family.PG.Action
