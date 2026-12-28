import Papers.GustBasic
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

lemma row_norm (ht : t∈Icc (0:ℝ) 2) : ‖D.row t‖≤80 := by
  rw [Ref.row,norm_smul,Real.norm_eq_abs,abs_of_nonneg (add_nonneg wp.le ht.1)]
  linarith only [H.gen_norm,mul_le_mul_of_nonneg_right
    (add_le_add Wu ht.2) (norm_nonneg D.gen)]

lemma sb (ht : t∈Icc (0:ℝ) 2) : ‖D.slopeB t‖≤100 := by
  have h : ‖D.slopeB t‖≤‖D.A‖+‖D.row t‖ := grow_at D.F _
  linarith only [h,H.first,H.row_norm ht]

lemma gb : ‖D.B‖≤100 := by simpa only [Ref.slopeB_zero] using H.sb (t:=0) (by norm_num)

lemma eb : ‖D.f‖≤100*D.r^2 := by
  rw [mul_comm]
  exact H.readB.trans (mul_le_mul_of_nonneg_left H.gb (sq_nonneg _))

lemma mid_norm : ‖D.mid‖≤108 := by
  have h := norm_add_le (a • D.A) D.B
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap] at h
  rw [Ref.mid]
  linarith only [H.gb,H.first,h,mul_le_mul_of_nonneg_right au.le (norm_nonneg D.A)]

lemma standard : Perturbed D 0 D.f := by
  refine ⟨le_rfl,by norm_num,by rw [Ref.slopeB_zero];exact H.readB,?_⟩
  rw [Ref.exit_zero]
  simpa only [H.out_orth,sub_zero] using H.minor D.out
end Base

namespace Perturbed
variable (F : Perturbed D t f) (H : Base D)
include F H
lemma err : ‖f‖≤100*D.r^2 := by
  rw [mul_comm]
  exact F.read.trans (mul_le_mul_of_nonneg_left (H.sb ⟨F.pos,F.cap⟩) (sq_nonneg _))

lemma exit_norm : ‖D.exit t f‖≤700 := by
  have h1 : ‖D.slopeB t+f‖≤200 := by
    linarith only [norm_add_le (D.slopeB t) f,H.sb ⟨F.pos,F.cap⟩,F.err H,H.rs1]
  have ht := F.pos
  have hw := wp
  rw [Ref.exit]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+W+t),
    abs_of_pos hw]
  linarith only [mul_le_mul Wu h1 (norm_nonneg _) (by norm_num),
    mul_le_mul (show 1+W+t≤6 by linarith only [Wu,F.cap]) H.gen_norm (norm_nonneg _) (by norm_num)]

lemma sc : ‖D.slopeC t f‖≤710 := by
  have h : ‖D.slopeC t f‖≤‖D.A‖+‖D.exit t f‖ := grow_at D.F _
  linarith only [h,H.first,F.exit_norm H]

lemma bill_range (hh : ‖R‖≤710) : |D.bill t f R|≤250000*D.r^2 := by
  have h1 := inner_abs (H.sb ⟨F.pos,F.cap⟩) H.ea
  have h2 := inner_abs hh H.ea
  have h3 := inner_abs hh (F.err H)
  rw [Ref.bill]
  apply (abs_add_le _ _).trans
  rw [abs_mul W,abs_of_pos wp]
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  rw [abs_mul,abs_of_pos wp]
  linarith only [mul_le_mul Wu h1 (abs_nonneg _) (by norm_num),h2,
    mul_le_mul Wu h3 (abs_nonneg _) (by norm_num),sq_nonneg D.r]

lemma telescoped :
    ‖D.vector t (D.slopeC t f)‖^2+fee D.F 0 (D.row t)+
    fee D.F (D.row t) (D.exit t f)+(D.F.f (D.exit t f)-D.h)+t*⟪D.slopeB t,D.gen⟫ ≤
    K+250000*D.r^2 := by
  linarith only [tel0 D t f,H.ref,(abs_le.mp (F.bill_range H (F.sc H))).1]
end Perturbed

namespace Base
variable (H : Base D)
include H

lemma out_norm : ‖D.out‖≤700 := by simpa using H.standard.exit_norm H
lemma gc0 : ‖D.C₀‖≤710 := by simpa using H.standard.sc H

lemma tc : D.fieldCost≤600000 := by
  have h (x : E) (hx : ‖x‖≤700) : fee D.F D.y x≤732^2/2 := by
    apply (fee_cap _ _ _).trans
    have e : ‖D.y-x‖≤732 := by linarith only [norm_sub_le D.y x,H.yn,hx]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e 2) (by norm_num)
  have h₁ := mul_le_mul au.le (h 0 (by simp)) (H.fees _ _) (by norm_num)
  have h₂ := mul_le_mul au.le (h D.out H.out_norm) (H.fees _ _) (by norm_num)
  have h₃ : fee D.F D.y D.x ≤ 112^2/2 := by
    apply (fee_cap _ _ _).trans
    have hh : ‖D.x‖≤80 := by simpa using H.row_norm (t:=0) (by norm_num)
    have e : ‖D.y-D.x‖≤112 := by linarith only [norm_sub_le D.y D.x,H.yn,hh]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e 2) (by norm_num)
  rw [Ref.fieldCost,Ref.trialCost,Ref.row_zero,Ref.exit_zero]
  linarith only [h₁,h₂,h₃]
end Base

end PL01.Family.Coin.Noise.Growth
