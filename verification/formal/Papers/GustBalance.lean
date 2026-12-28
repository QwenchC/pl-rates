import Papers.GustProbe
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

lemma z_cap : ‖D.z‖^2≤K+250000*D.r^2 := by
  have h : 0≤D.tail := H.minor.gap_nn _
  have h' : 0≤D.slack := H.fees _ _
  linarith only [H.total,h,h']

lemma coarse_control : Control (D.resize D.coarse) 20000000 := by
  have h₁ : 0≤D.tail := H.minor.gap_nn _
  have h₂ : 0≤D.slack := H.fees _ _
  have he : ‖tip D.F 0‖≤8 := by simpa [tip,Ref.A] using H.first
  refine ⟨by norm_num,⟨H.cp.le,H.cu⟩,H.δp,H.τp,H.δτ.trans H.rsq,
    H.ratio.trans (mul_le_mul_of_nonneg_left H.larger H.τp.le),
    H.model,H.minor,H.ca,H.cb,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,H.prices⟩
  · exact (show ‖D.e‖≤20000000*D.coarse^2 by linarith only [H.ea,H.rsq,sq_nonneg D.coarse])
  · exact (show ‖D.f‖≤20000000*D.coarse^2 by linarith only [H.eb,H.rsq,sq_nonneg D.coarse])
  · exact H.gc.trans (by norm_num)
  · exact H.mid_norm.trans (by norm_num)
  · exact (norm_sub_le (tip D.F D.y) (tip D.F 0)).trans (by linarith only [he,H.ty])
  · exact (norm_sub_le (tip D.F D.y) D.C).trans (by linarith only [H.ty,H.gc])
  · exact (le_add_of_nonneg_right h₁).trans H.bands
  · exact (le_add_of_nonneg_left h₂).trans H.bands
  · exact H.output_gap.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  · exact H.z_cap.trans (by change _≤K+20000000*D.coarse^2;linarith only [H.rsq,sq_nonneg D.coarse])
  · exact le_trans (by change 1-20000000*D.coarse^2≤_;linarith only [H.rsq,sq_nonneg D.coarse])
      H.credit0

lemma balance_test :
    Tested D.F D.y (D.z-(D.coarse/2) • (D.A-D.B)) W
      (D.debt D.C+D.coarse/2*fee D.F D.y D.x) := by
  intro v s hv
  have e₀ : s≤fee D.F D.y 0+⟪D.A,v⟫ := hv 0
  have e₁ : s≤fee D.F D.y D.x+⟪D.B,v⟫ := hv D.x
  have e₂ := H.minor.test hv
  have h₀ : 0≤a-D.coarse/2 := by linarith only [H.cu,a_lower]
  have h₁ := H.cp
  have h₂ := ap
  rw [Ref.z,Ref.mid,W,Ref.debt]
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left]
  linear_combination (a-D.coarse/2)*e₀+(1+D.coarse/2)*e₁+a*e₂+
    D.coarse/2*H.fees D.y 0

lemma balance : ⟪D.z,D.A-D.B⟫≤13000000*D.coarse := by
  have hb : fee D.F D.y D.x ≤ 112^2/2 := by
    apply (fee_cap _ _ _).trans
    have hh : ‖D.x‖≤80 := by simpa using H.row_norm (t:=0) (by norm_num)
    have e : ‖D.y-D.x‖≤112 := by linarith only [norm_sub_le D.y D.x,H.yn,hh]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e 2) (by norm_num)
  have he := H.path (N:=2010000) (by norm_num) H.balance_test (by
    linarith only [H.debt_high,mul_le_mul_of_nonneg_left hb H.cp.le,H.cp,H.tc_nn])
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right] at he
  have hn : ‖D.A-D.B‖≤108 := by linarith only [norm_sub_le D.A D.B,H.first,H.gb]
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg D.coarse)
  apply le_of_mul_le_mul_left _ H.cp
  linarith only [he,hs,H.z_cap,H.rsq,sq_nonneg D.coarse]

lemma mid_balance : ⟪D.mid,D.A-D.B⟫≤14000000*D.coarse := by
  have he := H.balance
  rw [Ref.z,inner_add_left,real_inner_smul_left] at he
  have hh : ⟪D.C,D.A-D.B⟫=⟪D.C,D.f-D.e⟫ := by
    have ha := H.ca
    have hb := H.cb
    rw [Ref.gen,inner_add_right] at ha
    rw [Ref.readB,inner_add_right] at hb
    rw [inner_sub_right,inner_sub_right]
    linarith only [ha,hb]
  have h₁ : ‖D.f-D.e‖≤108*D.coarse := by
    linarith only [norm_sub_le D.f D.e,H.ea,H.eb,H.rs,H.larger]
  have h₂ := (abs_le.mp (inner_abs H.gc h₁)).1
  rw [hh] at he
  linarith only [he,mul_le_mul_of_nonneg_left h₂ ap.le,mul_le_mul_of_nonneg_right au.le H.cp.le,H.cp]
end Base

end PL01.Family.Coin.Noise.Growth
