import Papers.RillValue
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

theorem bounded_noise (hg : D.g=1) : D.ceiling≤H D.c := by
  have h (v : ℝ) (hv : 0<v) : D.ceiling≤K*v+2*W*a*D.dist/v-L*√D.dist+H D.c := by
    obtain ⟨F⟩ := D.beam D.best hv
    have he := F.upper
    rw [hg,one_mul] at he
    have hh := score_le F.feasible D.cp
    rw [score] at hh
    change D.ceiling≤K*v+2*W*a*D.mass D.best/v-L*F.plan.root+H D.c
    linarith only [he,hh]
  rcases D.nonneg.eq_or_lt with h₀|h₀
  · by_contra! hh
    let v := (D.ceiling-H D.c)/(2*K)
    have hp := Kp
    have hv : 0<v := div_pos (sub_pos.mpr hh) (by positivity)
    have hx := h v hv
    rw [←h₀,sqrt_zero,mul_zero,zero_div] at hx
    have hy : v*(2*K)=D.ceiling-H D.c := div_mul_cancel₀ _ (by positivity)
    linarith only [hx,hy,hh]
  let v := √(a/W)*√D.dist
  have hp := ap
  have hw := wp
  have hv : 0<v := by unfold v;positivity
  have hs : K*v^2=2*W*a*D.dist := by
    unfold v
    rw [K,mul_pow,sq_sqrt (by positivity),sq_sqrt h₀.le]
    field_simp
  have he : K*v+2*W*a*D.dist/v=L*√D.dist := by
    rw [←hs,mul_div_assoc,sq,show v*v/v=v by field_simp,L,K]
    unfold v
    ring
  linarith only [h v hv,he]

theorem large_noise (hg : D.g=0) : D.ceiling≤D.c*Noise.slope := by
  obtain ⟨F⟩ := D.beam 0 zero_lt_one
  have he := F.upper
  rw [hg,zero_mul,zero_add] at he
  exact he.trans (Noise.loss F.feasible D.cp)
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
