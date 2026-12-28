import Papers.DuneWorld
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
open Growth Fixed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {F : Smooth E}
variable {D : Ref E}

structure Window (D : Ref E) (X Z : E) (p q : ℝ) : Prop where
  speed : ‖Z‖^2≤K*(D.δ^2*credit D.F X)
  wall : ∀ Y, M*(D.δ^2*credit D.F X)-W*(D.δ^2*credit D.F X)*p ≤
    W*q*fee D.F X Y+⟪Z,negGrad D.F Y⟫
  output : ∀ Y,Minor D.F D.h Y →
    M*(D.δ^2*credit D.F X)-W*(D.δ^2*credit D.F X)*p ≤
    W*q*Growth.gap D.F D.h Y X+⟪Z,Y⟫

theorem window (H : Shared D) (X : E) (hb : 0<b) (hu : D.δ*b≤1) :
    ∃ Z, Window D X Z (D.δ*b) (D.δ/b) := by
  have hd := H.δp
  have hw := wp
  obtain ⟨v,hv,hf⟩ := H.model.slide (sq_pos_of_pos hd) X (r:=D.δ*b) ⟨by positivity,hu⟩
  have hz (Y : E) (w : ℝ)
      (h : (1-(1-D.δ*b)^2)*credit D.F X ≤ w+⟪Y,v⟫) :
      M*(D.δ^2*credit D.F X)-W*(D.δ^2*credit D.F X)*(D.δ*b) ≤
        W*(D.δ/b)*w+⟪(W*(D.δ/b)) • v,Y⟫ := by
    rw [real_inner_smul_left,real_inner_comm Y v,M]
    field_simp
    linear_combination h
  refine ⟨(W*(D.δ/b)) • v,?_,fun Y => hz _ _ (hf Y),fun Y h => hz _ _ (h.test hf)⟩
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,K]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  rw [show b^2*((W*(D.δ/b))^2*‖v‖^2)=W^2*(D.δ^2*‖v‖^2) by field_simp]
  linear_combination W^2*hv

end PL01.Family.Coin.Noise.OracleGame
