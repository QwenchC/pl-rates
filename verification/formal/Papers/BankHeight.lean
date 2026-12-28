import Papers.BankLimit
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

def height (B : Seed p ℓ β L) := B.z*B.S (-B.z)/B.F (-B.z)
lemma height_nn (B : Seed p ℓ β L) : 0≤height B :=
  div_nonneg (mul_nonneg B.run.hz.le (B.run.nn _ B.first_mem).1) B.fp.le
lemma height_eq (B : Seed p ℓ β L) : height B*B.F (-B.z)=B.z*B.S (-B.z) :=
  div_mul_cancel₀ _ B.fp.ne'
lemma height_zero (D : B.Straight) : height B=0 := by simp [height,D.zero]

lemma base_rule (D : B.Radial) :
    (1+B.z^2+(1+ℓ)*height B)*B.F (-B.z)=(1-ℓ)*B.z := by
  have h := B.first
  have k := B.second
  rw [Q] at h
  rw [P,D.v] at k
  linear_combination B.z*h+k+(1+ℓ)*height_eq B

lemma height_upper (D : B.Radial) :
    (1-ℓ)*height B≤1-B.z^2 := by
  have h := nq D
  have he := height_eq B
  have hf := base_rule D
  apply le_of_mul_le_mul_right _ B.fp
  rw [w,n] at h
  have h1 := mul_le_mul_of_nonneg_left h B.run.hz.le
  apply le_of_mul_le_mul_left _ (show 0<1+B.z^2 by positivity)
  linear_combination 2*h1+(2*(1-ℓ*B.z^2))*he-(1-B.z^2)*hf

lemma weight_lower (D : B.Radial) (hg : 3/5≤gamma ℓ B.z) :
    (1-B.z^2)*(1+B.z^2+(1+ℓ)*height B)≤2*(1-ℓ)*(height B+1)*(height B+B.z^2) := by
  obtain ⟨hf,hs⟩ := travel B hg
  rw [D.endF,w] at hf
  rw [w] at hs
  have ha := height_eq B
  have h₀ := base_rule D
  have hz := B.run.hz
  have hh := height_nn B
  have he : B.z*(1-B.z^2)≤2*(height B+1)*(height B+B.z^2)*B.F (-B.z) := by
    have he' := congrArg (fun x => B.z*(1-B.z^2)*x) D.stopX
    linear_combination B.z*hs+height B*hf+
      (-L*(1-B.z^2)-(1+B.z^2)-2*height B)*ha-he'
  apply le_of_mul_le_mul_left _ hz
  have hb : 0≤1+B.z^2+(1+ℓ)*height B :=
    add_nonneg (by positivity) (mul_nonneg (by linarith only [B.run.hl]) hh)
  linear_combination (1+B.z^2+(1+ℓ)*height B)*he+
    2*(height B+1)*(height B+B.z^2)*h₀

lemma height_bound (D : B.Radial) (hg : 3/5≤gamma ℓ B.z) (hl : 3/4≤ℓ) :
    3-4*B.z^2≤height B := by
  have h := weight_lower D hg
  have hq := sub_pos.mpr (zp B)
  have hh := height_nn B
  by_contra! hbad
  have h₁ : (1-B.z^2)*(4*(1+B.z^2)+7*height B)≤2*(height B+1)*(height B+B.z^2) := by
    have hh' : 0≤height B+B.z^2 := by positivity
    linear_combination 4*h+(4*(1-B.z^2)*height B+8*(height B+1)*(height B+B.z^2))*hl
  linarith only [h₁,mul_le_mul_of_nonneg_left hbad.le hh,
    mul_le_mul_of_nonneg_left hbad.le (show 0≤1+B.z^2 by positivity),hq]

lemma ratio_bound (D : B.Straight) (hg : 3/5≤gamma ℓ B.z) (hl : 3/4≤ℓ) :
    Mirror.Weave.ratio B≤41/32*B.z^2 := by
  have h := (travel B hg).2
  rw [w,D.zero,mul_zero,zero_add] at h
  have h₁ : 1-B.z*B.v≤2*B.z*B.F (-B.z) := by
    linarith only [D.stopX,congrArg (fun x => B.z*x) D.stopY,h]
  have hz := B.run.hz
  have hv := B.vp'
  have h₂ : (1+B.z*B.v)*B.F (-B.z)=(1-ℓ)*B.v := by
    linarith only [congrArg (fun x => B.v*x) D.first,D.next]
  have h₃ : 1≤(B.z*B.v)^2+B.z*B.v/2 := by
    linear_combination (1+B.z*B.v)*h₁+2*B.z*h₂+2*B.z*B.v*hl
  have h₄ : 32/41≤B.z*B.v := by
    by_contra! hbad
    nlinarith only [h₃,hbad,mul_pos hz hv]
  rw [Mirror.Weave.ratio,lever,← mul_div_assoc,mul_one,div_le_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_left h₄ hz.le]

end PL01.Family.PG.Transfer.Seed.Bank
