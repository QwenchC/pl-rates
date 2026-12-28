import Papers.LichenVelocity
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

structure Stage (r : Profile N) (F : Smooth E) (X : E → ℝ → E) : Prop where
  data : r.Good
  law : Fixed.State F r.δ
  path : Walks (r.δ^2) 0 (Coin.site F) X

namespace Profile
variable (r : Profile N) (F : Smooth E) (X : E → ℝ → E) (D : Mat N)
def point (x : ℝ) :=
  Fair.traceX r.p.val r.δ F X D ((r.step x).t/r.last.t)
def extra (x : ℝ) (i : Ix N) :=
  Saddle.slack (vectors F D) r.δ (Star.high r.δ F D r.p.val) (Fair.gapsAt r.p.val F D)
    r.last.t (r.point F X D x) (r.step x) i
def book (Z : E) (c x : ℝ) :=
  Saddle.score (vectors F D) (record F D) r.δ (Star.high r.δ F D r.p.val)
    (Fair.gapsAt r.p.val F D) r.last.t (Fair.traceX r.p.val r.δ F X D) Z c (r.step x)
def tax := slackSum r.p r.δ r.price r.last F D
def joint (H : Mat N) := r.tax F D+r.tax F H
def wall (x : ℝ) := r.extra F X D x r.p
end Profile

namespace Stage
variable (v : Stage r F X)
include v

lemma trial (D : Mat N) : Trial (vectors F D) (record F D) r.δ
    (Star.high r.δ F D r.p.val) (Fair.gapsAt r.p.val F D)
    (Fair.traceX r.p.val r.δ F X D) r.last.t := v.data.dual.trial v.path D
lemma tax_nn (D : Mat N) : 0 ≤ r.tax F D := v.data.dual.slack_nn v.law D
lemma joint_nn (D H : Mat N) : 0 ≤ r.joint F D H := add_nonneg (v.tax_nn _) (v.tax_nn _)
lemma joint_l (D H : Mat N) : r.tax F D ≤ r.joint F D H :=
  le_add_of_nonneg_right (v.tax_nn _)
lemma joint_r (D H : Mat N) : r.tax F H ≤ r.joint F D H :=
  le_add_of_nonneg_left (v.tax_nn _)
lemma nonneg (D : Mat N) (hx : x ∈ Icc (0:ℝ) r.h) :
    0 ≤ r.book F X D 0 0 x :=
  (v.data.path hx).nonneg (v.trial D) (fun i => (v.data.prior i).le)
    (v.data.arc.le_end v.data.dp hx)
lemma charge (D : Mat N) :
    r.rate*r.book F X D 0 0 r.h ≤ r.tax F D := by
  unfold Profile.book
  change r.rate*Saddle.score _ _ _ _ _ _ _ _ _ r.last ≤ _
  rw [(v.trial D).end_score]
  exact le_add_of_nonneg_right (Mass.paid_nn v.data.dual.fees
    (losses_nn v.law v.data.dp D))

lemma bound (D : Mat N) (hx : x ∈ Icc (0:ℝ) r.h) :
    r.rate*r.book F X D 0 0 x ≤ r.tax F D :=
  (mul_le_mul_of_nonneg_left (v.data.arc.mono (v.trial D) (Z:=0) (c:=0) le_rfl (by simp)
    hx (right_mem_Icc.mpr v.data.pos.le) hx.2) v.data.rp.le).trans (v.charge D)
lemma time (hx : x ∈ Icc (0:ℝ) r.h) : (r.step x).t / r.last.t ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (v.data.step_time hx).le v.data.dual.time.le,
    (div_le_one v.data.dual.time).mpr (v.data.arc.le_end v.data.dp hx)⟩
lemma slack_nn (D : Mat N) (hx : x ∈ Icc (0:ℝ) r.h) (i : Ix N) :
    0 ≤ r.extra F X D x i :=
  (v.trial D).nn (A:=r.step x) (v.data.step_time hx).le (v.data.arc.le_end v.data.dp hx) i
end Stage

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
