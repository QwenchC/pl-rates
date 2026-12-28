import Papers.YarrowEnergy
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}
local instance : NeZero Gamma.cfg.n := ⟨by decide +kernel⟩

lemma regular_energy (z : Triple) (hx : z.2.1 0<1) (hb : 0<z.2.1 1) (hs : 0<z.2.1 3) :
    DifferentiableAt ℝ energy z := by
  have hh := sub_pos.mpr hx
  have hl := add_pos_of_pos_of_nonneg (one_div_pos.mpr hb) (sq_nonneg (z.2.1 4))
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg z.1) (add_pos_of_pos_of_nonneg
    (one_div_pos.mpr hl) (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg z.1)) hs.le))
  unfold energy
  fun_prop (disch:=first | positivity | assumption)
lemma origin : input image Delta.mark=input Gamma.path Delta.mark := by
  rw [input,input,show image Delta.mark=Gamma.path Delta.mark from same_point]
lemma inputOK : DifferentiableAt ℝ energy (input image Delta.mark) :=
  regular_energy _ solved.xu solved.B solved.S

lemma input_diff : DifferentiableAt ℝ (input Gamma.path) Delta.mark := by
  have ht := Gamma.regular (Gamma.domain (show Delta.mark∈Icc Delta.mark Gamma.mark from
    ⟨le_rfl,ordered.2.1.le⟩))
  have hv : DifferentiableAt ℝ Gamma.path Delta.mark := by
    apply differentiableAt_pi.mpr
    exact fun i => (Follows.an ht i).differentiableAt
  have hp : ratio Delta.mark∈Ioo (0:ℝ) 1 := ⟨ratio_pos ordered.1,ratio_lt _⟩
  have hq := (slope hp).differentiableAt.comp Delta.mark (ratio_smooth _).differentiableAt
  exact differentiableAt_id.prodMk (hv.prodMk hq)
lemma difference :
    HasDerivAt (input image) (deriv (input Gamma.path) Delta.mark) Delta.mark := by
  have hu : HasDerivAt (fun x => input image x-input Gamma.path x) 0 Delta.mark := by
    have hs : (fun x => input image x-input Gamma.path x)=
        (fun x => ((0:ℝ),image x-Gamma.path x,(0:ℝ))) := by
      funext x
      simp [input,Prod.mk_sub_mk]
    rw [hs]
    exact (hasDerivAt_const _ _).prodMk (path_match.prodMk (hasDerivAt_const _ _))
  have hh := hu.add input_diff.hasDerivAt
  rw [zero_add] at hh
  apply hh.congr_of_eventuallyEq
  exact Eventually.of_forall fun x => (sub_add_cancel _ _).symm

end PL01.Family.TwoQuery.Slate.Boundary
