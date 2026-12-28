import Papers.GustReadings
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G H f o i j : E}
variable {D : Ref E} {T : Observation E}

lemma Seen.tip_step (H : Seen D T N) :
    tip D.F (D.start T)-tip D.F 0=T.t • (D.mid+T.shift+T.P) := by
  rw [tip,tip,H.point,zero_add,Ref.start,Ref.mid]
  change _-D.A=_
  module

/-- Exact remainder in the ordinary and bend slack comparisons. -/
lemma Seen.slack_identity (H : Seen D T N) :
    T.t*D.slack=fee D.F 0 (D.start T)+(1-T.t)*fee D.F (D.start T) 0+
       T.t*fee D.F (D.start T) D.x+
       T.t^2*(⟪D.mid,T.P⟫+⟪T.shift,T.P⟫+‖T.P‖^2) := by
  have e : T.t*D.slack=fee D.F 0 (D.start T)+(1-T.t)*fee D.F (D.start T) 0+
       T.t*fee D.F (D.start T) D.x+T.t*⟪T.P,tip D.F (D.start T)-tip D.F 0⟫ := by
    simp only [Ref.slack,fee,tip,H.point,Ref.A,Ref.B,inner_add_left,inner_add_right,
      inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    ring
  rw [e,H.tip_step,real_inner_smul_right,inner_add_right,inner_add_right,
    real_inner_comm T.P D.mid,real_inner_comm T.P T.shift,real_inner_self_eq_norm_sq]
  ring

lemma Seen.mix_identity (H : Seen D T N) (X : E) :
    (1-T.t)*fee D.F X 0+T.t*fee D.F X D.x+
      T.t*⟪T.P,tip D.F X-tip D.F (D.start T)⟫-fee D.F X (D.start T)=
    (1-T.t)*fee D.F (D.start T) 0+T.t*fee D.F (D.start T) D.x := by
  simp only [fee,tip,H.point,Ref.A,Ref.B,inner_add_left,inner_add_right,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

lemma tested_C (H : Minor D.F D.h R) : Tested D.F D.y (D.mid+a • R) W (D.debt R) := by
  intro v s hv
  have hx := hv 0
  have hy := hv D.x
  have ha := ap
  rw [W,Ref.debt,Ref.mid,Ref.A,Ref.B,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left]
  linear_combination a*hx+hy+a*H.test hv

lemma tested_P (B₀ : Control D N) (H : Seen D T N) (hθ : 0≤θ)
    (hu : θ≤1) (ht : θ≤a*T.t) :
    Tested D.F D.y (D.z+θ • T.P) W
      (D.debt D.C+θ*⟪T.P,tip D.F D.y-tip D.F (D.start T)⟫) := by
  intro v s hv
  let b := θ/T.t
  have hb : 0≤b := div_nonneg hθ H.rate.le
  have hbt : b*T.t=θ := div_mul_cancel₀ _ H.rate.ne'
  have hp : 0≤a-b*(1-T.t) := by
    have he : b≤a := (div_le_iff₀ H.rate).mpr ht
    linarith only [he,hbt,hθ]
  have hn : 0≤1-b*T.t := by linarith only [hu,hbt]
  have hd := hv (D.start T)
  rw [H.point,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_add_left] at hd
  have h₀ : s≤fee D.F D.y 0+⟪D.A,v⟫ := hv 0
  have h₁ : s≤fee D.F D.y D.x+⟪D.B,v⟫ := hv D.x
  have h₂ := B₀.minor.test hv
  have hm := H.mix_identity D.y
  have ha := ap
  have h₃ := mul_nonneg (sub_nonneg.mpr H.cap) (B₀.model.fees (sq_pos_of_pos B₀.δp) (D.start T) 0)
  have h₄ := mul_nonneg H.rate.le (B₀.model.fees (sq_pos_of_pos B₀.δp) (D.start T) D.x)
  rw [← hbt,Ref.z,Ref.debt,Ref.mid,W]
  simp only [inner_add_left,real_inner_smul_left]
  linear_combination (a-b*(1-T.t))*h₀+(1-b*T.t)*h₁+a*h₂+b*hd + b*h₃ + b*h₄ - b*hm

end PL01.Family.Coin.Noise.Growth
