import Papers.LichenSample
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

lemma book_shift (r : Profile N) (F : Smooth E) (X : E → ℝ → E)
    (D : Mat N) (Z : E) (c x : ℝ) (hd : 0 < r.δ) :
    r.book F X D (r.δ • Z) c x=r.book F X D 0 0 x+⟪Z,r.point F X D x⟫+
    r.δ*⟪Z,evalVec (vectors F D) (r.step x).path⟫+c*(r.step x).len := by
  simp only [Profile.book,Saddle.score,Saddle.loss,real_inner_smul_left,inner_zero_left,zero_div,
    zero_mul,add_zero,Profile.point,mul_div_cancel_left₀ _ hd.ne']

namespace Stage
variable (v : Stage r F X)
include v

lemma obstacle (D H : Mat N) (hx : x ∈ Icc (0:ℝ) r.h) :
    ⟪Fair.deltaG F D H r.p,r.point F X D x⟫ ≤
      r.δ*r.wall F X D x+r.δ^2*fee F (positions F D r.p.val) (positions F H r.p.val) := by
  have he := shift_paid v.path (positions F D r.p.val) (positions F H r.p.val) (v.time hx)
  rw [Profile.wall,Profile.extra,Saddle.slack,Fair.gapsAt,paid_read v.data.dual.index.le,fee_self,
    mul_div_cancel₀ _ v.data.dp.ne',Fair.deltaG,inner_sub_left]
  simp only [Star.high,Fair.grad_eq,Profile.point,Fair.traceX]
  linarith only [he]

lemma end_point (D : Mat N) : r.point F X D r.h=0 := by
  change Fair.traceX _ _ _ _ D (r.last.t/r.last.t)=0
  rw [div_self v.data.dual.time.ne']
  exact (v.trial D).test.stop

lemma change (D : Mat N) (Z : E) (hc : 0 ≤ c)
    (hz : ‖r.δ • Z‖^2 ≤ 2*c*r.ω) (hx : x ∈ Icc (0:ℝ) r.h) :
    ⟪Z,r.point F X D x⟫-r.δ*⟪Z,evalVec (vectors F D) (r.leg x)⟫ ≤
    r.tax F D/r.rate+c*r.h := by
  have he := v.data.arc.mono (v.trial D) hc hz hx (right_mem_Icc.mpr v.data.pos.le) hx.2
  change r.book F X D (r.δ • Z) c x ≤ r.book F X D (r.δ • Z) c r.h at he
  rw [book_shift _ _ _ _ _ _ _ v.data.dp,book_shift _ _ _ _ _ _ _ v.data.dp,
    v.end_point,inner_zero_right] at he
  rw [Profile.leg,Fair.vec_sub,inner_sub_right]
  have hh := mul_le_mul_of_nonneg_left (v.data.length hx) hc
  have hu := (le_div_iff₀' v.data.rp).mpr (v.charge D)
  unfold Profile.last at hh ⊢
  linarith only [he,hh,hu,v.nonneg D hx]
end Stage

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
