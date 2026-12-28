import Papers.TransferJet
/-! A first integral for the transfer entries. Its residual satisfies a scalar
differential equation and its square cannot increase from zero. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

def residual (p ℓ q A G J : ℝ) :=
  p*((p-ℓ)+ℓ*q*(1-p))*G+(q*(p-ℓ)+(1-p))*J-2*p*(1-ℓ)*A

namespace Frame
variable (L : Frame p ℓ)
def gapE (t : ℝ) := residual p ℓ (t^2) (L.diag t) (L.G t) (L.J t)

lemma gap0 : L.gapE 0=0 := by
  rw [gapE,residual,L.initial.1,L.initial.2,L.unit.1]
  ring

lemma gapC (h : t∈Ico (0:ℝ) 1) : ContinuousAt L.gapE t := by
  have := L.cA ((abs_of_nonneg h.1).trans_lt h.2)
  have := L.cG h
  have := L.cJ h
  unfold gapE residual
  fun_prop

set_option maxHeartbeats 1400000 in
lemma gapD (hz : 0<z) (hu : z<1) :
    HasDerivAt L.gapE ((ℓ*z^4-1)*L.gapE z/scale ℓ z) z := by
  have D := L.jq hz hu
  have h1 := ((((D.const_mul ℓ).mul_const (1-p)).const_add (p-ℓ)).const_mul p).mul (L.jg hz hu)
  have h2 := (((D.mul_const (p-ℓ)).add_const (1-p)).mul (L.jj hz hu))
  have h3 := (L.ja hz hu).const_mul (2*p*(1-ℓ))
  convert! ((h1.add h2).sub h3) using 1
  have hs := L.sc hz hu
  field_simp
  unfold gapE residual vz va vj vg
  ring

theorem balance (h : z∈Ico (0:ℝ) 1) :
    residual p ℓ (z^2) (L.diag z) (L.G z) (L.J z)=0 := by
  have he : -L.gapE 0^2≤ -L.gapE z^2 := by
    refine Transfer.increase (u:=fun t => -L.gapE t^2) h.1
      (fun v e => ((L.gapC ⟨e.1,e.2.trans_lt h.2⟩).pow 2).neg.continuousWithinAt) ?_
    intro t ht
    have hu := ht.2.trans h.2
    refine ⟨_,((L.gapD ht.1 hu).pow 2).neg,?_⟩
    have hs := L.sc ht.1 hu
    have hp : 0<1-ℓ*t^4 := by
      rw [show t^4=(t^2)^2 by ring]
      exact npos L.lt ((abs_of_nonneg (sq_nonneg t)).trans_lt (by nlinarith [ht.1]))
    norm_num
    field_simp
    linarith only [mul_nonneg hp.le (sq_nonneg (L.gapE t))]
  rw [L.gap0] at he
  change L.gapE z=0
  nlinarith
end Frame
end PL01.Family.PG.Transfer
