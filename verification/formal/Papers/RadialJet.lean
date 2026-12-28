import Papers.RadialPoint
/-! Implicit radial equation and derivatives of β and L₀. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}
namespace Spot
variable (D : L.Spot z)
include D

lemma rad_der (hz : 0<z) :
    HasDerivAt L.rad (-L.partialZ z/(L.norm z*scale ℓ z)) z := by
  have q := L.jq hz D.hu
  have a := (L.jj hz D.hu).const_mul (1-ℓ)
  have b := (((L.ja hz D.hu).const_mul (2*(1-ℓ))).sub_const 1).sub_const ℓ
  have c := (q.const_add 1).sub ((q.const_mul (1-ℓ)).mul (L.jg hz D.hu))
  obtain ⟨d,hd,he⟩ := D.radial_root.derivative a b c
  have hs := L.sc hz D.hu
  have hn := D.norm_pos
  convert! hd using 1
  apply (div_eq_iff (mul_pos hn hs).ne').mpr
  change L.norm z*d+((1-ℓ)*(vj p ℓ (z^2) (L.diag z) (L.J z)/scale ℓ z))*L.rad z^2+
    (2*(1-ℓ)*(va p ℓ (z^2) (L.G z) (L.J z)/scale ℓ z))*L.rad z = _ at he
  field_simp at he
  unfold partialZ Radial.partialZ
  linarith only [he]

lemma lr_der (hz : 0<z) :
    HasDerivAt L.rL (n ℓ z*L.direction z/(L.norm z*scale ℓ z)) z := by
  have h := (L.ja hz D.hu).add ((L.jj hz D.hu).mul (D.rad_der hz))
  have hs := L.sc hz D.hu
  have hn := D.norm_pos
  convert! h using 1
  field_simp
  have e := Radial.dir_eq (p:=p) D.req
  unfold direction norm partialZ n
  linarith only [e]

lemma br_der (hz : 0<z) :
    HasDerivAt L.rβ (L.d z^2*n ℓ z*L.speed z/(L.norm z*scale ℓ z)) z := by
  have q := L.jq hz D.hu
  have r := D.rad_der hz
  have dh : HasDerivAt L.den _ z := (q.const_add 1).add (r.const_mul (1+ℓ))
  have hd := (hasDerivAt_const z (1-ℓ)).div dh D.den_pos.ne'
  have h := (hd.mul (r.add q)).const_sub 1
  have hc := D.den_pos
  have hs := L.sc hz D.hu
  have hn := D.norm_pos
  have he := sub_pos.mpr L.lt
  convert! h using 1
  simp only [Pi.add_apply,Pi.div_apply,d,zero_mul,zero_sub]
  field_simp
  have e := Radial.time_eq (p:=p) D.req
  unfold den norm partialZ n speed
  linarith only [congrArg (fun x => (1-ℓ)*x) e,e]
end Spot
end Frame
end PL01.Family.PG.Transfer
