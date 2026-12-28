import Papers.RillBeyond
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma drop_tilt : st D.tilt≤0 := by
  obtain ⟨F⟩ := D.beam 0 zero_lt_one
  let T := D.ℓ₂/D.S^2-D.root*a*(D.B ⬝ D.e/D.S^2)-
    (a:ℝ*)*(D.e ⬝ D.P/D.S^2)+F.second+len F.rotate^2/2+
    (1+(a:ℝ*))*budget referenceCost*(D.rad^2/D.S^2)
  have e₁ := D.middle.divdot D.e_lim (sq_nonneg _)
  have e₂ := D.e_lim.dotdiv D.P_small (sq_nonneg _)
  have e₃ := (F.bounded D.anchor).2.1
  have e₄ := ((F.rotate_lim.pow 2).near.div two (by norm_num)).lim
  have e₅ := ((one.lim.add (const a).lim).mul (const (budget referenceCost)).lim).mul D.rat_lim
  have ht : Lim T := ((((D.l₂_lim.sub ((D.rootN.lim.mul (const a).lim).mul e₁)).sub
    ((const a).lim.mul e₂)).add e₃).add e₄).add e₅
  have h : D.S^2*T=D.ℓ₂-D.root*a*D.B ⬝ D.e-(a:ℝ*)*D.e ⬝ D.P+
      D.S^2*(F.second+len F.rotate^2/2)+(1+(a:ℝ*))*budget referenceCost*D.rad^2 := by
    unfold T
    have := D.Spos
    field_simp
    ring
  apply D.finite_tilt.near.le (ht.small D.rootN)
  apply le_of_mul_le_mul_left _ (mul_pos D.rootP D.Spos)
  rw [show D.root*D.S*(D.root*T)=D.S^2*T by linear_combination D.S*T*D.root_sq,h]
  linarith only [D.capP,D.costP,F.halfP,sq_nonneg (len D.P)]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
