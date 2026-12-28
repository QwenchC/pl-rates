import Papers.AlderError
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
variable {m : Mix N}
namespace Duel
variable (w : Duel r m F X)
include w

lemma crossing (hx : x ∈ Icc (0:ℝ) r.h)
    (hs : r.wall F X (m.plus r) x+r.wall F X (m.minus r) x ≤ 4*m.S r F/r.normFactor) :
    |⟪m.diff r F,r.π₀ F (m.minus r) x⟫| ≤ m.error r F := by
  have h₁ := w.shared (D:=m.plus r) (H:=m.minus r) (.inl ⟨rfl,rfl⟩) hx
  have h₂ := w.shared (D:=m.minus r) (H:=m.plus r) (.inr ⟨rfl,rfl⟩) hx
  rw [show Fair.deltaG F (m.minus r) (m.plus r) r.p= -m.diff r F by
      rw [Mix.diff,Fair.deltaG,Fair.deltaG,neg_sub],inner_neg_left] at h₂
  have hx' := w.transport hx
  have ha : 0 ≤ r.wall F X (m.plus r) x := w.toStage.slack_nn _ hx _
  have hb : 0 ≤ r.wall F X (m.minus r) x := w.toStage.slack_nn _ hx _
  have hz : 0 ≤ 4*r.h*m.count r*m.w r F :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w.data.pos.le) w.count_nn) (sq_nonneg _)
  rw [←Mix.diff] at h₁
  rw [Mix.error,Mix.factor,abs_le]
  simp only [div_eq_mul_inv] at hs h₁ h₂ ⊢
  constructor <;> linarith only [hz,ha,hb,hs,h₁,h₂,hx']

lemma point (hx : x ∈ Icc (0:ℝ) r.h)
    (hy : y ∈ Icc (0:ℝ) r.h) (he : y-x=r.h/4) :
    ∃ u ∈ Icc x y,|⟪m.diff r F,r.π₀ F (m.minus r) u⟫| ≤ m.error r F := by
  obtain ⟨u,hu,hs⟩ := w.toStage.sample (m.plus r) (m.minus r) hx hy he
  exact ⟨u,hu,w.crossing (Icc_subset_Icc hx.1 hy.2 hu) hs⟩

lemma weighted :
    r.a*⟪m.diff r F,vectors F (m.minus r) r.p⟫+r.b*⟪m.diff r F,vectors F (m.minus r) r.q⟫ ≤
      54/(r.δ*r.h^2)*m.error r F := by
  have hp := w.data.pos
  obtain ⟨u,hu,ha⟩ := w.point (x:=0) (y:=r.h/4) (left_mem_Icc.mpr hp.le)
    ⟨by positivity,by linarith⟩ (by ring)
  obtain ⟨z,hz,hb⟩ := w.point (x:=r.h/2) (y:=3*r.h/4) ⟨by positivity,by linarith⟩
    ⟨by positivity,by linarith⟩ (by ring)
  have hu' : u ∈ Icc (0:ℝ) r.h := ⟨hu.1,by linarith only [hu.2,hp]⟩
  have hz' : z ∈ Icc (0:ℝ) r.h := ⟨by linarith only [hz.1,hp],by linarith only [hz.2,hp]⟩
  let f := fun i => ⟪m.diff r F,vectors F (m.minus r) i⟫
  rw [Profile.π₀,right_vec,w.data.combine f hu'] at ha
  rw [Profile.π₀,right_vec,w.data.combine f hz'] at hb
  exact w.data.pair.extract w.data.dp hp w.err_nn hu hz (abs_le.mp ha).1 (abs_le.mp hb).2
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
