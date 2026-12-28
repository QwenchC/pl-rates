import Papers.AlderCompare
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c J : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}

def Profile.K (r : Profile N) := 54/(r.δ*r.h^2)
def Profile.A (r : Profile N) := 20+(10*r.a+r.K*5/r.normFactor)/r.b
def Mix.B (m : Mix N) (r : Profile N) :=
  1+2*m.D r.q+r.K*m.factor r/r.b

lemma Profile.Good.Kp (v : r.Good) : 0 < r.K :=
  div_pos (by norm_num) (mul_pos v.dp (sq_pos_of_pos v.pos))

variable {m : Mix N}
namespace Duel
variable (w : Duel r m F X)
include w

lemma Bp : 0 < m.B r := by
  have h₁ := w.data.dp
  have h₂ := w.data.ap
  have h₃ := w.data.pos
  have h₄ := w.data.bp
  have h₅ := w.count_nn
  have h₆ := w.inputs.nonneg r.q
  have h₇ := w.data.Kp
  unfold Mix.B Mix.factor Mix.common
  positivity

theorem budget :
    m.τ*(m.cross r F (m.plus r)+m.cross r F (m.minus r)) ≤
      r.A*m.S r F+m.B r*m.w r F := by
  have h₁ := w.data.bp
  have h₂ := mul_le_mul_of_nonneg_left w.before
    (add_nonneg w.data.ap.le h₁.le)
  have h₃ := mul_le_mul_of_nonneg_left w.after h₁.le
  have h₄ := mul_le_mul_of_nonneg_left w.sum_cross h₁.le
  have ha : r.b*r.A=20*r.b+(10*r.a+r.K*5/r.normFactor) := by
    rw [Profile.A,mul_add,mul_div_cancel₀ _ h₁.ne',mul_comm r.b]
  have hb : r.b*m.B r=(1+2*m.D r.q)*r.b+r.K*m.factor r := by
    rw [Mix.B,mul_add,mul_div_cancel₀ _ h₁.ne',mul_comm r.b]
  have hh := w.weighted
  rw [←Profile.K,Mix.error] at hh
  apply le_of_mul_le_mul_left _ h₁
  rw [mul_add r.b,←mul_assoc r.b r.A,←mul_assoc r.b (m.B r),ha,hb]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,h₂,h₃,h₄]
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
