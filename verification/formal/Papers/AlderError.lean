import Papers.AlderDrift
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

variable {i j n : ℕ} {l : Ix N}

namespace Mix
variable (m : Mix N) (r : Profile N) (F : Smooth E)
def common := r.δ+2*r.δ*r.h^2*r.a
def factor := (common r+4*r.h*m.count r)
def error := 5*m.S r F/r.normFactor + m.factor r*m.w r F
end Mix

variable {m : Mix N}
namespace Duel
variable (w : Duel r m F X)
include w

lemma fees_le :
    fee F (positions F (m.plus r) r.p.val) (positions F (m.minus r) r.p.val) ≤ m.w r F ∧
    fee F (positions F (m.minus r) r.p.val) (positions F (m.plus r) r.p.val) ≤ m.w r F :=
  ⟨(le_add_of_nonneg_right (w.fees _ _)).trans w.short,
    (le_add_of_nonneg_left (w.fees _ _)).trans w.short⟩

lemma shared (hd : D=m.plus r ∧ H=m.minus r ∨ D=m.minus r ∧ H=m.plus r)
    (hx : x ∈ Icc (0:ℝ) r.h) :
    ⟪Fair.deltaG F D H r.p,r.π₀ F D x⟫ ≤
      r.wall F X D x+m.S r F/r.normFactor+Mix.common r*m.w r F := by
  have h₁ : fee F (positions F D r.p.val) (positions F H r.p.val) ≤ m.w r F := by
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
    · exact w.fees_le.1
    exact w.fees_le.2
  have h₂ : ‖Fair.deltaG F D H r.p‖^2 ≤ 4*m.w r F := by
    rcases hd with ⟨h₁',h₂'⟩|⟨h₁',h₂'⟩
    · rw [h₁',h₂'];exact w.diff_sq
    rw [h₁',h₂',Fair.deltaG,norm_sub_rev]
    exact w.diff_sq
  have h₃ : r.tax F D ≤ m.S r F := by
    rcases hd with ⟨h₁',_⟩|⟨h₁',_⟩
    · rw [h₁'];exact w.toStage.joint_l _ _
    rw [h₁'];exact w.toStage.joint_r _ _
  have ha := w.data.ap
  have hp := w.data.dp
  unfold Mix.common
  linarith only [w.toStage.estimate D H hx,mul_le_mul_of_nonneg_left h₁ hp.le,
    div_le_div_of_nonneg_right h₃ w.data.norm_pos.le,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ r.δ*r.h^2*r.a by positivity)]

lemma err_nn : 0 ≤ m.error r F := by
  have h₁ := w.data.dp
  have h₂ := w.data.ap
  have h₃ := w.data.pos
  have h₄ := w.data.norm_pos
  have h₅ := w.count_nn
  have h₆ := w.joint_pos
  unfold Mix.error Mix.factor Mix.common Mix.w
  positivity
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
