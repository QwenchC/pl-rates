import Papers.MirrorWronskian
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma dtop (ht : t∈B.arcSet) (hr : B.S B.z<1) (c b : ℝ) :
    HasDerivAt (top B c b)
    (((t-drag ℓ t)*top B c b t-p*rwgt ℓ t*base B c b t+
      mass B c t*(B.S t-B.v*t-c+t^2*B.S t))/w t) t := by
  have a := room ht hr
  have d := (((hasDerivAt_id' t).mul a.ds).sub_const B.v).sub
    ((hasDerivAt_id' t).const_mul c)
  convert! ((right ht hr).sub ((dadjust ht hr c b).mul a.dv)).add
    ((dmass ht hr c).mul d) using 1
  simp only [top,base,Pi.mul_apply,Pi.sub_apply,drag]
  have := a.hw
  field_simp
  unfold w
  ring

lemma combine (B : Seed p ℓ β L) (hc : 0<c) (b t : ℝ) :
    B.rv t*base B c b t+B.S t*top B c b t=mass B c t*(c-B.S t)*(B.v-t*B.S t) := by
  have he := (div_mul_cancel₀ (B.S t*B.rv (-t)+B.S (-t)*B.rv t) (mul_pos hc B.vp').ne')
  rw [← mass] at he
  rw [top,base]
  linear_combination -he

end PL01.Family.PG.Transfer.Seed.Mirror
