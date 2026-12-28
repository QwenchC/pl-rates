import Papers.ModeEnds
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable {B : Seed p ℓ β L}

namespace Straight
variable (D : B.Straight)
include D

lemma stopX : B.S B.z+B.z*B.h=1 := by simpa [D.zero] using B.stopX
lemma stopY : B.z*B.S B.z+B.h=B.v := by simpa [D.zero] using B.stopY
lemma hp : 0<B.h := by
  have he := mul_le_of_le_one_right B.run.hz.le B.s_unit
  linarith only [he,D.v,D.stopY]
lemma hv : B.h<B.v := by linarith only [mul_pos B.run.hz B.s_pos,D.stopY]
lemma unit : B.S B.z<1 := by linarith only [D.stopX,mul_pos B.run.hz D.hp]
lemma first : B.z*B.F (-B.z)=1-β := by
  have e := B.first
  rw [Q,D.zero] at e
  linarith only [e]
lemma next : B.F (-B.z)=(β-ℓ)*B.v := by simpa [P,D.zero] using B.second
lemma bp : ℓ<β := by
  have h := B.fp
  rw [D.next] at h
  exact sub_pos.mp (pos_of_mul_pos_left h B.vp'.le)

lemma rate : 0<ℓ+B.F B.z/B.h := by
  have hh := mul_lt_mul_of_pos_left D.hv (sub_pos.mpr D.bp)
  have e : β-ℓ<B.F B.z/B.h :=
    (lt_div_iff₀ D.hp).mpr (hh.trans_le (D.next.symm.le.trans B.f_final))
  have he := B.s_pos
  have h1 := B.run.hz
  have h2 : B.z*B.v<1 := by
    have h4 : B.z^2<1 := by nlinarith only [h1,B.run.ht]
    nlinarith only [congrArg (B.z*·) D.stopY,D.stopX,mul_lt_mul_of_pos_right h4 he]
  have h0 := mul_lt_of_lt_one_right (sub_pos.mpr D.bp) h2
  have h3 := D.first
  rw [D.next] at h3
  linarith only [B.run.hl,e,h0,h3]

end Straight
def initial := fun (B : Seed p ℓ β L) => L*B.S B.z
def lineFactor := fun (B : Seed p ℓ β L) => B.z/B.v
def penalty := fun (B : Seed p ℓ β L) => L*B.h/B.F (-B.z)
def finalRate := fun (B : Seed p ℓ β L) => B.F B.z/B.h+p

namespace Straight
variable (D : B.Straight)
include D
lemma price : B.finalRate*B.h=L*B.F (-B.z) := by
  rw [finalRate,add_mul,div_mul_cancel₀ _ D.hp.ne']
  exact B.stopW
lemma bal1 : L=B.initial+B.penalty*(1-β) := by
  rw [initial,penalty,← D.first]
  have := B.fp
  field_simp
  linear_combination -L*D.stopX
lemma bal2 : L=B.lineFactor*B.initial+B.penalty*(β-ℓ) := by
  have h : β-ℓ=B.F (-B.z)/B.v := (div_eq_iff B.vp'.ne').mpr D.next |>.symm
  rw [initial,penalty,lineFactor,h]
  have := B.fp
  have := B.vp'
  field_simp
  linear_combination -L*D.stopY
end Straight
end Seed
end PL01.Family.PG.Transfer
