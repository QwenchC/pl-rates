import Papers.ReturnBranch
import Papers.PriceGood
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

open Cutoff
def tiltMap (B : Seed p ℓ β L) (t : ℝ) := B.z*Polys.Tbar (B.z^2) (t/B.z)
lemma factor_range (B : Seed p ℓ β L) : B.lineFactor∈Icc (B.z^2) 1 := by
  have h : B.z*B.v≤1 := by
    have he := mul_nonneg (wpos B.run.right).le
      (add_nonneg B.s_pos.le (mul_nonneg B.lp.le (B.run.nn _ B.first_mem).1))
    unfold w at he
    linarith only [he,B.stopX,congrArg (B.z*·) B.stopY]
  exact ⟨(le_div_iff₀ B.vp').mpr (by linarith only [mul_le_mul_of_nonneg_left h B.run.hz.le]),
    (div_le_iff₀ B.vp').mpr (by simpa using B.hv)⟩
namespace Bend
variable (Z : Polys.Zone (B.z^2) (t/B.z) ℓ)
include Z

lemma der : HasDerivAt B.tiltMap (Polys.dT (B.z^2) (t/B.z)) t := by
  have e := (Z.der.comp t ((hasDerivAt_id' t).div_const B.z)).const_mul B.z
  convert! e using 1
  have := B.run.hz
  field_simp

omit Z in
lemma scalar (B : Seed p ℓ β L) (t : ℝ) : B.tiltMap t = 8*(B.z+t)/Polys.K (B.z^2) (t/B.z) := by
  have := B.run.hz
  rw [tiltMap,Polys.Tbar]
  field_simp

lemma cap_eq : 1-t*B.tiltMap t=9*w t/Polys.K (B.z^2) (t/B.z) := by
  rw [scalar B t]
  have := Z.kpos
  have := B.run.hz
  field_simp
  rw [Polys.K,w]
  field_simp
  ring

lemma low : 0≤B.tiltMap t := by
  have e := Z.hy.1
  rw [le_div_iff₀ B.run.hz] at e
  rw [scalar B t]
  exact div_nonneg (mul_nonneg (by norm_num) (by linarith only [e])) Z.kpos.le

lemma tip (h : t∈B.arcSet) : 0<1-t*B.tiltMap t := by
  rw [cap_eq Z]
  exact div_pos (mul_pos (by norm_num) (wpos (B.run.inside_arc h))) Z.kpos
lemma flip :
    B.tiltMap t-t=bump B.z t*(1-t*B.tiltMap t) := by
  rw [cap_eq Z,scalar B t]
  have := Z.kpos
  have := B.run.hz
  field_simp
  rw [Polys.K,w,bump]
  field_simp
  ring
lemma high (h : t∈B.arcSet) : t≤B.tiltMap t := by
  rw [← sub_nonneg,flip Z]
  apply mul_nonneg _ (tip Z h).le
  unfold bump
  linarith only [B.run.hz,h.2]
end Bend
end Seed
end PL01.Family.PG.Transfer
