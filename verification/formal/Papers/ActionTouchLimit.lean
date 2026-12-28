import Papers.ActionTouch
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m k σ Jx δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Line

variable {F : ℝ → State} {R l u : ℝ → ℝ} {C : ℝ}
variable (B : Model E p ℓ β)

namespace Initial
variable (A : Initial ℓ β a m k F R)
include A

lemma linear1 :
    Tendsto (fun y => (R y*(1-β)-(F y).H)*(F y).r) (𝓝[>] a) (𝓝 0) := by
  have g := (A.edge.mul_const (1-β)).sub A.first
  rw [sub_self] at g
  exact g.congr (fun _ => by ring)
lemma linear2 :
    Tendsto (fun y => (-R y*(β-ℓ)-(F y).N)*(F y).r) (𝓝[>] a) (𝓝 0) := by
  have g := (A.edge.neg.mul_const (β-ℓ)).sub A.second
  rw [sub_self] at g
  exact g.congr (fun _ => by ring)
lemma quadratic :
    Tendsto (fun y => ((F y).A-R y*ℓ)*(F y).r^2) (𝓝[>] a) (𝓝 0) := by
  have g := A.main.sub ((A.edge.mul A.pos).mul_const ℓ)
  rw [mul_zero,zero_mul,sub_zero] at g
  exact g.congr (fun _ => by ring)

lemma error_limit (M : ℝ) :
    Tendsto (fun y => error B (F y) (R y) M m k) (𝓝[>] a) (𝓝 0) := by
  have h := (((A.quadratic.abs.mul_const (M^2/2)).add
    ((A.linear1.abs.mul_const ‖B.X‖).mul_const M)).add
    ((A.linear2.abs.mul_const ‖B.Y‖).mul_const M)).add (A.extra B)
  simp only [abs_zero,zero_mul,zero_add] at h
  exact h

lemma touch : B.Touch a (fun y => (F y).r) R
    (fun y => B.value (F y) B.X (debt B.sec B.jump)
    (debit (1-β) (β-ℓ) m k B.X B.Y)) := by
  intro M _ ε he
  filter_upwards [(A.error_limit B M).eventually (gt_mem_nhds he), A.sign]
    with y hy h
  intro z hz hr
  have e := (estimate B h.1 h.2.1 h.2.2 hz hr).trans (le_of_lt hy)
  unfold barrier
  linarith only [e]
end Initial
end Line
end PL01.Family.PG.Action
