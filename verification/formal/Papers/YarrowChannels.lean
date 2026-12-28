import Papers.YarrowAnalytic
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

namespace DA
lemma divBy {f g : Pair → ℝ} (hf : DA f) (hg : DA g) (hp : 0<g center) :
    DA (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using! hf.mul (hg.inv hp.ne')
lemma one : DA (fun _ => 1) := differentiableAt_const _

lemma b_pos : 0<(K center).b := solved.b
lemma y_pos : 0<(K center).y := solved.y
lemma z_pos : 0<(K center).z := solved.z
lemma t_pos : 0<center.2 := solved.t
lemma a_pos : 0<(K center).a := sq_pos_of_pos solved.pos
lemma l_pos : 0<lengthT (K center).z center.2 := lengthT_pos z_pos _
lemma time : DA (fun p => p.2) := differentiableAt_snd
lemma reachLen : DA (fun p => lengthT (K p).z p.2) := by
  unfold lengthT
  have hh := divBy one (level.pow 2) (sq_pos_of_pos z_pos)
  exact ((time.pow 2).add hh).sqrt (Real.sqrt_pos.mp l_pos).ne'
lemma base0 : DA (fun p => (K p).I₀ p.2) :=
  (diff₀ w τ time).add ((divBy time reachLen l_pos).mul (diff₀ basis reachLen β))
lemma base1 : DA (fun p => (K p).I₁ p.2) :=
  (diff₁ w τ time).add (diff₁ basis reachLen β)
lemma base2 : DA (fun p => (K p).I₂ p.2) :=
  (diff₂ w τ time).add ((divBy reachLen time t_pos).mul (diff₂ basis reachLen β))
lemma endZ : DA (fun p => (K p).IZ p.2) :=
  (diff₂ w τ time).add ((divBy one (time.mul reachLen) (mul_pos t_pos l_pos)).mul (diff₀ basis reachLen β))
lemma endJ : DA (fun p => (K p).IJ p.2) := by
  have h := (reachLen.mul (diff₁ basis reachLen β)).sub (diff₀ basis reachLen β)
  simp only [Key.IJ,cJ,Pattern.gap,sag_eq]
  exact divBy h reachLen l_pos
lemma endI : DA (fun p => (K p).II p.2) :=
  divBy ((divBy one (level.pow 2) (sq_pos_of_pos z_pos)).sub
    (reachLen.mul β)) time t_pos
end DA

end PL01.Family.TwoQuery.Slate.Boundary

