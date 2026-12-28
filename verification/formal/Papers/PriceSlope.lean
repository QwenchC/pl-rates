import Papers.PriceSpace
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

namespace Room
variable (H : B.Room T c t)
include H

lemma ds : HasDerivAt B.S ((t*B.S t+B.rv t)/w t) t := by
  convert! B.run.ds t (B.run.inside_arc H.mem) using 1
  have := H.hw
  have := H.hn
  rw [rv,rwgt]
  field_simp

lemma dr : HasDerivAt (rwgt ℓ) (-2*t*(1-ℓ)/(n ℓ t)^2) t := by
  convert! (dω t).div (dν ℓ t) H.hn.ne' using 1
  rw [n,w]
  ring

lemma dv : HasDerivAt B.rv ((p*rwgt ℓ t*B.S t+
    (t-3*t*(1-ℓ)/n ℓ t)*B.rv t)/w t) t := by
  convert! H.dr.mul (B.run.df t (B.run.inside_arc H.mem)) using 1
  have := H.hw
  have := H.hn
  rw [rv,rwgt]
  field_simp
  unfold n w
  ring

omit H in
lemma factor {d s e X v t r a b Z : ℝ} (hw : 0<d) (hu : 0<Z) (hv : 0<v)
    (hz : Z=v+s*X) :
    (((a*r*s+(t-b)*v)/d)*Z-v*((a*r*s+(t-b)*v)/d+
       ((t*s+v)/d*X+s*e)))/Z^2 =
    (a*r*s/v*(v/Z)-v*X/Z-s*(v/Z)*(d*e+a*r+b*X-X^2)/Z)/d := by
  field_simp
  rw [hz]
  ring

lemma dcoin : HasDerivAt (B.coin T)
    ((p*rwgt ℓ t*B.S t/B.rv t*B.coin T t-B.rv t*T t/B.U T t-
      B.S t*B.coin T t*Ω p ℓ T t/B.U T t)/w t) t := by
  convert! H.dv.div (H.dv.add (H.ds.mul H.smooth.hasDerivAt)) H.hu.ne' using 1
  simp only [coin,Ω,Pi.add_apply,Pi.mul_apply]
  rw [show 3*t*(1-ℓ)*T t/n ℓ t=3*t*(1-ℓ)/n ℓ t*T t by ring]
  exact (factor (s:=B.S t) (t:=t) (X:=T t) (e:=deriv T t) (a:=p) (r:=rwgt ℓ t)
    (b:=3*t*(1-ℓ)/n ℓ t) H.hw H.hu H.rv_pos rfl).symm
end Room
end Seed
end PL01.Family.PG.Transfer
