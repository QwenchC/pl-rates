import Papers.CherryCancel
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ x y u s t : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}
variable {m : Mix N}
variable {b : Bonus N}

namespace Duel
variable (w : Duel r m F X)
include w
lemma gain (h : b.Good r m) :
    2*b.gain r m ≤ m.S r F+
      linear (b.target r m 1) (record F (m.plus r))+
      linear (b.target r m (-1)) (record F (m.minus r)) := by
  have h₁ := h.charge
  have h₂ := w.Bp
  have h₃ := h.rho
  have h₄ : m.w r F ≤ m.τ^2*b.rV r m*b.sum r (record F (m.plus r)) := by
    rw [Mix.w,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.radius F) (sq_nonneg _)
  have pay := mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ b.ρ+b.e*m.B r/2 by positivity)
  have h₅ : b.gain r m ≤ b.coeff r m*b.sum r (record F (m.plus r)) := by
    rw [Bonus.gain,mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (w.initial h) h.pos
  rw [add_assoc,w.bonus]
  unfold Bonus.coeff at h₅
  linarith only [h₅,pay,mul_le_mul_of_nonneg_left w.budget h₁.le,
    mul_le_mul_of_nonneg_right h.small w.joint_pos,mul_le_mul_of_nonneg_left w.arm_bound h₃]
end Duel

def totalFee (r : Profile N) (m : Mix N) (b : Bonus N) :=
  residual (prices r.p r.δ r.price r.last) (m.plus r) (priceRow r m b 1)+
    residual (prices r.p r.δ r.price r.last) (m.minus r) (priceRow r m b (-1))
def loss (F : Smooth E) (D : Mat N) := output F (absolute (lift D)) N

theorem fair (v : r.Good) (u : m.Valid r) (h : b.Good r m)
    (h₁ : Modest (m.plus r)) (h₂ : Modest (m.minus r))
    (hf : ConvexPL (r.δ^2/(1+r.δ^2)) F) (h₀ : F.f 0=1) :
    (loss F (m.plus r)+loss F (m.minus r))/2 ≤
      endpoint r.δ r.price r.last+totalFee r m b/2-r.δ^2*b.gain r m := by
  have st := prepare v.dp rfl hf h₀
  obtain ⟨X,hX⟩ := st.law.walk (sq_pos_of_pos v.dp)
  have w : Duel r m (scaled F v.dp) X := ⟨⟨v,st,hX⟩,u⟩
  have hp := v.dual.assess st h₁ (W:=priceRow r m b 1) le_rfl
  have hm := v.dual.assess st h₂ (W:=priceRow r m b (-1)) le_rfl
  rw [scaled_out,mul_div_cancel₀ _ (pow_ne_zero 2 v.dp.ne')] at hp hm
  have hi := w.gain h
  rw [add_assoc,←w.offset b] at hi
  unfold Mix.S Profile.joint Profile.tax at hi
  unfold loss totalFee
  linarith only [hp,hm,mul_le_mul_of_nonneg_left hi (sq_nonneg r.δ)]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
