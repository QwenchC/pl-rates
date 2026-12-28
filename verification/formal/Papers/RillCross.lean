import Papers.RillTangent
import Papers.RillCurl
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)
variable (I : Tag)

lemma cross_price (hx : 0<x) :
    let J := Micro.plain x
    D.principal J-D.principal I + D.radius J^2-D.radius I*D.radius J+
      (1+x)*(x-I.idx)*D.fund J ≤ (1+x)*(D.charge I-D.charge J) := by
  intro J
  have hj : J.idx=x := Tag.idx_p hx.le
  have hf : Near (D.aFee J/D.S^2) (D.fund J) := (D.a_lim J (by rwa [hj])).near
  have ht := ((D.own_price hx).sub (D.ordinary_price I hx)).add ((const (x-I.idx)).mul hf)
  have hu := (D.charge_lim I).sub (D.charge_lim J)
  have h := D.cross I J
  rw [hj,dot_sub] at h
  have h₁ := ht.le hu (by
    rw [Hyperreal.coe_sub,←mul_div_assoc,←sub_div,←add_div,←sub_div]
    exact div_le_div_of_nonneg_right h (sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤1+x by positivity)
  rw [mul_add,mul_sub,←mul_assoc,←mul_assoc,
    mul_inv_cancel₀ (by positivity : 1+x≠0)] at h₂
  change _≤(1+x)*(D.charge I-D.charge J) at h₂
  unfold J at *
  linarith only [h₂,D.transverse_le I (Micro.plain x)]

lemma far_price (hx : 0<x) :
    let J := Micro.plain x
    D.principal J+D.radius J^2+(1+x)*x*D.fund J ≤ (1+x)*(D.ell-D.charge J) := by
  intro J
  have hj : J.idx=x := Tag.idx_p hx.le
  have hf : Near (D.aFee J/D.S^2) (D.fund J) := (D.a_lim J (by rwa [hj])).near
  have h₁ := (D.charge_lim J).add ((const x).mul hf)
  have h := (h₁.add (D.own_price hx)).le D.l_lim.near (by
    rw [←mul_div_assoc,←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [D.own J,hj]
    exact add_le_add (le_add_of_nonneg_right (D.bFee_nn _)) le_rfl)
  have h₂ := mul_le_mul_of_nonneg_left h (show 0≤1+x by positivity)
  rw [mul_add,←mul_assoc (1+x) (1+x)⁻¹,mul_inv_cancel₀ (by positivity : 1+x≠0)] at h₂
  unfold ell J
  unfold J at h₂
  linarith only [h₂]

lemma bend_price (t : ℝ) :
    D.ell-D.charge (bend t)=D.principal (bend t)+D.kappa t+D.radius (bend t)^2/2 := by
  let J := bend t
  have hb := (D.pressure_lim t).sub (((D.length_lim J).pow 2).div two (by norm_num))
  have hp := D.P_cost J J
  have he := (D.charge_lim J).add hb |>.add hp
  have hx := D.l_lim.near.uniq (he.also (show _=D.ℓ/D.S^2 by
    rw [D.own J]
    simp only [J,E,Tag.idx_b,Hyperreal.coe_zero,div_pow]
    ring))
  unfold ell principal kappa delay
  rw [hx,D.transverse_self,D.len_split]
  simp only [J,Tag.time_b,Tag.bend_t]
  ring
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
