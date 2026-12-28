import Papers.MirrorOrbit
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

variable (ht : t∈B.arcSet) (hr : B.S B.z<1)
include ht hr

lemma dmass (c : ℝ) : HasDerivAt (mass B c)
    ((2*t-drag ℓ t)*mass B c t/w t) t := by
  have a := room ht hr
  convert! (((a.ds.mul (right ht hr)).add
    ((left ht hr).mul a.dv)).div_const (c*B.v)) using 1
  simp only [mass,drag];ring

lemma dadjust (c b : ℝ) : HasDerivAt (adjust B c b) (t*mass B c t/w t) t := by
  convert! ((((dν ℓ t).mul (dmass ht hr c)).div_const (1-ℓ)).const_sub b) using 1
  have h : 0<1-ℓ := sub_pos.mpr B.run.lt
  have hw := (room ht hr).hw
  have hn := (room ht hr).hn
  rw [drag]
  field_simp
  unfold w n
  ring

lemma dbase (c b : ℝ) : HasDerivAt (base B c b)
    ((t*base B c b t-top B c b t-mass B c t*(B.v+c*t-2*t*B.S t))/w t) t := by
  convert! (left ht hr).add ((dadjust ht hr c b).mul (room ht hr).ds) using 1
  simp only [base,top];ring

end PL01.Family.PG.Transfer.Seed.Mirror
