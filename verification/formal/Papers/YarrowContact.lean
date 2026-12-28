import Papers.YarrowSystem
import Papers.YarrowStability
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

def original (e : ℝ) := (key e).system (low e).t
def other (e : ℝ) := (key e).system (params e).t
lemma original_zero {u : ℝ} (hu : u∈Ioc (0:ℝ) Delta.mark) :
    original u=0 := Root.matching (Delta.solved hu).root rfl

lemma original_derivative : HasDerivAt original 0 Delta.mark := by
  apply hasDerivAt_pi.mpr
  intro i
  have h₀ := (DA.system i).comp Delta.mark (differentiableAt_id.prodMk Germ.germ_t.differentiableAt)
  have ht : DifferentiableAt ℝ (fun e => original e i) Delta.mark := h₀
  have hh : Delta.mark/2<Delta.mark := half_lt_self ordered.1
  have he : EqOn (fun e => original e i) (fun _ => 0) (Icc (Delta.mark/2) Delta.mark) := by
    intro u hu
    change original u i=0
    rw [original_zero (show u∈Ioc (0:ℝ) Delta.mark from
      ⟨(half_pos ordered.1).trans_le hu.1,hu.2⟩)]
    rfl
  have hu := deriv_agree hh he (right_mem_Icc.mpr hh.le) ht (differentiableAt_const _)
  exact ht.hasDerivAt.congr_deriv (hu.trans (hasDerivAt_const _ _).deriv)

lemma interchange : HasDerivAt (fun e => other e-original e) 0 Delta.mark := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := hasDerivAt_pi.mp (Key.fixed at_joint) i
  exact swap (f:=fun p => (K p).system p.2 i) (s:=Delta.mark) (t:=(low Delta.mark).t)
    (DA.system i) h Germ.t₁.differentiableAt Germ.germ_t.differentiableAt same_t rfl

theorem flat : HasDerivAt (fun x => Gamma.system.real Gamma.cfg.n x (params x).v)
    0 Delta.mark := by
  have hd := interchange.add original_derivative
  have he : HasDerivAt other 0 Delta.mark := by
    have h : (fun e => other e-original e)+original=other := by
      funext u;rw [Pi.add_apply];exact sub_add_cancel _ _
    rwa [h,zero_add] at hd
  exact he.congr_of_eventuallyEq transform

def image (x : ℝ) : Point Gamma.cfg := (params x).v

theorem path_match : HasDerivAt (fun x => image x-Gamma.path x) 0 Delta.mark :=
  Follows.contact (V:=image) (Gamma.regular (Gamma.domain ⟨le_rfl,ordered.2.1.le⟩))
    (continuousAt_pi.mpr (fun i => (Germ.params_an i).continuousAt)) same_point flat

end PL01.Family.TwoQuery.Slate.Boundary
