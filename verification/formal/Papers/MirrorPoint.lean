import Papers.MirrorLaw
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

/-- Each comparison involves the two orbit samples at t and -t, and scalar parameters. -/
structure Signs (B : Seed p ℓ β L) (c b t : ℝ) : Prop where
  den : 0<base B c b t
  low : 0≤ top B c b t
  raised : t*base B c b t≤ top B c b t
  cap : t*top B c b t≤base B c b t
  quad : (1-ℓ)*rwgt ℓ t*base B c b t^2≤ mass B c t*
      ((B.v-c*t)*top B c b t+(c-B.v*t-B.S t*w t)*base B c b t)

lemma back_j (ht : t∈B.arcSet) (hr : B.S B.z<1) (hc : B.S B.z<c)
    (hn : 0<base B c b t) (x : ℝ) :
    B.U (angle B c b) t*(B.back (angle B c b) c t+x*B.j (angle B c b) t) =
      mass B c t/base B c b t*((B.v-t*B.S t)*(angle B c b t-t)+
        x*(c-B.S t)*(1-t*angle B c b t)) := by
  have hu := sub_pos.mpr ((B.run.s_max ht).trans_lt hc)
  have hv := sub_pos.mpr (room ht hr).angle
  rw [budget (B.s_pos.trans hc) hn,back,j]
  rw [mul_add,mul_add]
  congr 1
  · calc
      _ = mass B c t/base B c b t*(B.v-t*B.S t)*
          ((angle B c b t-t)/(c-B.S t)*(c-B.S t)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hu.ne',mul_assoc]
  calc
    _ = mass B c t/base B c b t*(x*(c-B.S t))*
        ((1-t*angle B c b t)/(B.v-t*B.S t)*(B.v-t*B.S t)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hv.ne'];ring

lemma ode (ht : t∈B.arcSet) (hr : B.S B.z<1) (hc : B.S B.z<c)
    (hn : 0<base B c b t) :
    Ω p ℓ (angle B c b) t=B.U (angle B c b) t*
      (B.back (angle B c b) c t-B.j (angle B c b) t) := by
  rw [sub_eq_add_neg,← neg_one_mul (B.j _ _),back_j ht hr hc hn,
    (angular_deriv ht hr hn).2]
  ring

end PL01.Family.PG.Transfer.Seed.Mirror
