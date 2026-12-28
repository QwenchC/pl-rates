import Papers.MirrorFlux
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma angular_deriv (ht : t∈B.arcSet) (hr : B.S B.z<1) (hn : 0<base B c b t) :
    DifferentiableAt ℝ (angle B c b) t ∧
    Ω p ℓ (angle B c b) t=mass B c t/base B c b t*
      ((B.v+c*t-2*t*B.S t)*angle B c b t+(B.S t-B.v*t-c+t^2*B.S t)) := by
  have he := (dtop ht hr c b).div (dbase ht hr c b) hn.ne'
  refine ⟨he.differentiableAt,?_⟩
  rw [Ω,show deriv (angle B c b) t=_ from he.deriv]
  have := (room ht hr).hw
  rw [angle,drag]
  have := (room ht hr).hn
  field_simp
  ring

lemma budget (hc : 0<c) (hn : 0<base B c b t) :
    B.U (angle B c b) t=mass B c t/base B c b t*(c-B.S t)*(B.v-t*B.S t) := by
  rw [U,angle]
  field_simp
  simpa only [mul_comm t (B.S t)] using combine B hc b t

end PL01.Family.PG.Transfer.Seed.Mirror
