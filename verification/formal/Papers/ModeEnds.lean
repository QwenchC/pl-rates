import Papers.ModeAt
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable (B : Seed p ℓ β L)

structure Radial : Prop where
  stop : B.h=0
  v : B.v=B.z
  pos : 0<B.S (-B.z)
structure Straight : Prop where
  v : B.z<B.v
  zero : B.S (-B.z)=0

include B in
lemma high : β<1 := by
  have h := B.first
  unfold Q at h
  have h1 := (B.run.nn _ B.first_mem).1
  linarith only [h,h1,mul_pos B.run.hz B.fp]
lemma s_pos : 0<B.S B.z := (B.run.strict _ (right_mem_Ioc.mpr B.span)).1
lemma s_unit : B.S B.z≤1 := by
  linarith only [B.stopX,mul_nonneg B.run.hz.le B.nn,
    mul_nonneg B.lp.le (B.run.nn _ B.first_mem).1]
lemma f_final : B.F (-B.z)≤B.F B.z :=
  (B.run.reflect (right_mem_Icc.mpr B.run.hz.le)).2

lemma e_form (t : ℝ) (ht : |t|<1) :
    (t^2+ratioE p ℓ)*B.F t^2-2*p*t*(1+ratioE p ℓ)*B.S t*B.F t+
    p*(1+ℓ*t^2*ratioE p ℓ)*B.S t^2=arcE p ℓ B.S B.F 0 :=
  (B.run.expand t).symm.trans (B.run.e_same ht)
lemma mark_eq (t : ℝ) :
    B.mark t=t*(1+ratioE p ℓ)*B.F t-(1+ℓ*t^2*ratioE p ℓ)*B.S t := by
  unfold mark stroke Q P
  ring
lemma pay (k : ℝ) :
    B.income k B.z*arcE p ℓ B.S B.F 0=B.flux k B.z*B.mark B.z-k*B.mark (-B.z) :=
  div_mul_cancel₀ _ B.run.e_pos.ne'
lemma ks (k : ℝ) : (B.flow k).K B.z*B.S B.z=B.flux k B.z :=
  div_mul_cancel₀ _ B.s_pos.ne'

namespace Radial
variable {B : Seed p ℓ β L} (D : B.Radial)
include D
lemma stopX : B.S B.z+L*B.S (-B.z)=1 := by
  have h := B.stopX
  rw [D.stop] at h
  linarith only [h]
lemma endF : B.F B.z=L*B.F (-B.z) := by simpa [D.stop] using B.stopW
lemma flux : B.flux L B.z=1 := by
  apply mul_right_cancel₀ (B.f_pos B.last_mem).ne'
  rw [B.flux_final,one_mul,D.endF]
lemma unit : B.S B.z<1 := by linarith only [D.stopX,mul_pos B.lp D.pos]
lemma positive (ht : t∈B.arcSet) : 0<B.S t := by
  rcases ht.1.eq_or_lt with rfl|h
  · exact D.pos
  exact (B.run.strict t ⟨h,ht.2⟩).1
omit D in
lemma earlier : B.S (-B.z)≤B.S B.z := B.run.s_max B.first_mem
end Radial
end Seed
end PL01.Family.PG.Transfer
