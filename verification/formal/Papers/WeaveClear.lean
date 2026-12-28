import Papers.WeaveRight
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma crest_eq (h : B.Room T c t) :
    crest B c T t=(B.v-t*B.S t)*B.U T t*B.v*(T t-t)+
      B.U T t*(c*(B.v-t*B.S t)+B.S t*(B.v-c*t))*(1-t*T t)-
      c*(B.v-t*B.S t)^2*((1-ℓ)*rwgt ℓ t)+B.S t*(B.v-c*t)*(B.v-t*B.S t)*Ω p ℓ T t := by
  have hh := sub_pos.mpr h.sl
  have he := sub_pos.mpr h.angle
  have hb : (c-B.S t)*B.back T c t=T t-t := mul_div_cancel₀ _ hh.ne'
  have hj : (B.v-t*B.S t)*B.j T t=1-t*T t := mul_div_cancel₀ _ he.ne'
  rw [crest,surplus,excess]
  linear_combination B.v*(B.v-t*B.S t)*B.U T t*hb+
    (c*(B.v-t*B.S t)+B.S t*(B.v-c*t))*B.U T t*hj

lemma restore_num (hs : 0≤ s) (hc : 0<c) (hu : c≤1) (hv : 0<v) (hl : 0<v-t*s)
    (hi : 0≤ i) (hj : 0≤j) (ho : 0≤o) (hb : 0≤b) (hk : k*v=1)
    (he : d≤b*(i+k*j)+s*((1-k*t)*o+d*k*t+(1-k*t)*b/(v-t*s)*j)) :
    0≤(v-t*s)*b*v*i+b*(c*(v-t*s)+s*(v-c*t))*j-c*(v-t*s)^2*d+s*(v-c*t)*(v-t*s)*o := by
  have ht : (v-t*s)*((1-k*t)*b/(v-t*s))=(1-k*t)*b := mul_div_cancel₀ _ hl.ne'
  have h0 := mul_le_mul_of_nonneg_left he (mul_pos (mul_pos hc hv) hl).le
  have h1 : 0≤(1-c)*v*((v-t*s)*b*i+s*(v-t*s)*o+s*b*j) := by
    have := sub_nonneg.mpr hu
    positivity
  linarith only [h0,h1,congrArg (fun x => c*v*s*j*x) ht,
    congrArg (fun x => c*((v-t*s)*b*j-s*t*(v-t*s)*o+s*d*t*(v-t*s)-s*t*b*j)*x) hk]

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
