import Papers.LichenShift
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

namespace Profile
variable (r : Profile N)
def normFactor := r.rate*r.δ*r.ω*r.a*r.h
def π₀ (F : Smooth E) (D : Mat N) (x : ℝ) := evalVec (vectors F D) (r.leg x)
lemma Good.norm_pos (v : r.Good) : 0 < r.normFactor :=
  mul_pos (mul_pos (mul_pos (mul_pos v.rp v.dp) v.speed) v.ap) v.pos
end Profile

namespace Stage
variable (v : Stage r F X)
include v

lemma estimate (D H : Mat N) (hx : x ∈ Icc (0:ℝ) r.h) :
    ⟪Fair.deltaG F D H r.p,r.π₀ F D x⟫ ≤
    r.wall F X D x+r.δ*fee F (positions F D r.p.val) (positions F H r.p.val)+
      r.tax F D/r.normFactor+r.δ*r.h^2*r.a/2*‖Fair.deltaG F D H r.p‖^2 := by
  let κ := r.h*r.ω*r.a
  let P := Fair.deltaG F D H r.p
  let c := r.δ^2*r.h^2*r.ω*r.a^2*‖P‖^2/2
  have hd := v.data.dp
  have hh := v.data.pos
  have hw := v.data.speed
  have ha := v.data.ap
  have hl := v.data.rp
  have hc : 0 ≤ c := by unfold c; positivity
  have hz : ‖r.δ • ((-κ) • P)‖^2 ≤ 2*c*r.ω := by
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,c,κ]
    exact le_of_eq (by ring)
  have hv := v.change D _ hc hz hx
  rw [real_inner_smul_left,real_inner_smul_left] at hv
  have hm : r.tax F D/r.normFactor*(r.δ*κ)=r.tax F D/r.rate := by
    unfold Profile.normFactor κ
    field_simp
  have hk : 0 < κ := by unfold κ; positivity
  apply le_of_mul_le_mul_right _ (mul_pos hd hk)
  change ⟪P,r.π₀ F D x⟫*_ ≤ (_+_+_+_*‖P‖^2)*_
  have hu := v.obstacle D H hx
  change ⟪P,r.point F X D x⟫ ≤ _ at hu
  unfold c at hv
  unfold Profile.π₀
  unfold κ at hm hv ⊢
  linarith only [hv,hm,mul_le_mul_of_nonneg_left hu (mul_pos (mul_pos hh hw) ha).le]
end Stage

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
