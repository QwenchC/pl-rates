import Papers.GustPilot
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

namespace Base
variable (H : Base D)
include H

lemma tc_nn : 0≤D.fieldCost := add_nonneg
  (add_nonneg (mul_nonneg ap.le (H.fees _ _)) (H.fees _ _)) (mul_nonneg ap.le (H.fees _ _))

lemma square : D.coarse^2=D.r^2+D.r*D.fieldCost :=
  sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg H.rp.le H.tc_nn))
lemma larger : D.r≤D.coarse := by
  apply le_of_sq_le_sq _ (show 0≤D.coarse from sqrt_nonneg _)
  rw [H.square]
  exact le_add_of_nonneg_right (mul_nonneg H.rp.le H.tc_nn)
lemma cp : 0<D.coarse := H.rp.trans_le H.larger
lemma cu : D.coarse≤1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [H.square]
  linarith only [H.rs,H.radius.2,mul_le_mul_of_nonneg_left H.tc H.rp.le]
lemma rsq : D.r^2≤D.coarse^2 := pow_le_pow_left₀ H.rp.le H.larger 2
lemma csq : D.coarse^2≤D.coarse := by nlinarith only [H.cp,H.cu]
lemma delta : D.δ^2≤D.r^2 := by
  linarith only [mul_le_mul_of_nonneg_left H.ratio H.δp.le,
    mul_le_mul_of_nonneg_right H.δτ H.rp.le,
    mul_le_mul_of_nonneg_left H.ru (sq_nonneg D.r)]

lemma credit0 : 1-1100*D.r^2 ≤ D.δ^2*credit D.F D.y := by
  have hx := H.model.1 0 D.y
  have he := inner_abs H.first H.yn
  rw [Ref.A,negGrad,inner_neg_left,abs_neg] at he
  simp only [sub_zero,zero_div,zero_mul,add_zero] at hx
  have hy : D.F.f 0-1100≤credit D.F D.y := by
    rw [credit,real_inner_self_eq_norm_sq]
    linarith only [hx,(abs_le.mp he).1,pow_le_pow_left₀ (norm_nonneg _) H.gy 2]
  linarith only [H.unit,H.delta,mul_le_mul_of_nonneg_left hy (sq_nonneg D.δ)]

lemma path (hm : 0≤N) (ht : Tested D.F D.y Z W b)
    (hb : b≤2*D.fieldCost+N*D.coarse) :
    K-(20012+6*N)*D.coarse^2 ≤ ‖Z‖^2 := by
  have hn := H.rp
  have ht' := H.τp
  have hd := H.δp
  have hs := H.cp
  have hf := H.tc_nn
  have hw := wp
  have hk := Kp
  have hu := H.δτ.trans H.rs1
  have h₁ := weighted H.model hd ht' hu hw.le ht
  change K*(D.δ^2*credit D.F D.y)*(1-D.δ*D.τ)-2*W*D.δ*b/D.τ ≤ _ at h₁
  have he := sub_nonneg.mpr hu
  have hz : 0≤1100*K*D.r^2*D.δ*D.τ := by positivity
  have h₂ : K-20000*D.coarse^2≤K*(D.δ^2*credit D.F D.y)*(1-D.δ*D.τ) := by
    linear_combination K*(1-D.δ*D.τ)*H.credit0+K*H.δτ+hz+
      1101*D.r^2*Ku+182*sq_nonneg D.r+20000*H.rsq
  have h₃ : 2*W*D.δ*b/D.τ≤(12+6*N)*D.coarse^2 := by
    rw [div_le_iff₀ ht']
    have hx : D.r*D.fieldCost≤D.coarse^2 := by linarith only [H.square,sq_nonneg D.r]
    linear_combination 2*W*D.δ*hb+2*W*(2*D.fieldCost+N*D.coarse)*H.ratio+
      2*D.τ*D.r*(2*D.fieldCost+N*D.coarse)*Wu+12*D.τ*hx+
      6*N*D.τ*D.coarse*H.larger
  linarith only [h₁,h₂,h₃]

omit H in
lemma field_test (D : Ref E) (t : ℝ) (f : E) :
    Tested D.F D.y (D.vector t (D.slopeC t f)) W (D.trialCost t f) := by
  intro v s hv
  rw [W,Ref.vector,Ref.trialCost,Ref.A,Ref.slopeB,Ref.slopeC,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left]
  have ha := ap
  linear_combination a*hv 0+hv (D.row t)+a*hv (D.exit t f)

lemma z_low : K-20012*D.coarse^2≤‖D.mid+a • D.C₀‖^2 := by
  have h := H.path (N:=0) le_rfl (field_test D 0 D.f)
    (by rw [← Ref.fieldCost];linarith only [H.tc_nn])
  simpa [Ref.vector,Ref.mid] using h
end Base

end PL01.Family.Coin.Noise.Growth
