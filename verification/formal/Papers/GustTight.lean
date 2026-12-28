import Papers.GustShared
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

def factor : ℝ := 150000000+500*U₀

namespace Shared
variable (H : Shared D)
include H

lemma linear_first : D.slack≤20000000*D.coarse := by
  have he : 0≤D.tail := H.minor.gap_nn _
  linarith only [he,H.bands,H.csq]

lemma linear_last : D.tail≤20000000*D.coarse := by
  have he : 0≤D.slack := H.fees _ _
  linarith only [he,H.bands,H.csq]

lemma dy : ‖tip D.F D.y-tip D.F 0‖≤80 := by
  have he : ‖tip D.F 0‖≤8 := by simpa [tip,Ref.A] using H.first
  linarith only [H.ty,he,norm_sub_le (tip D.F D.y) (tip D.F 0)]

lemma yb : fee D.F D.y D.x≤(20000000+80*U₀)*D.coarse := by
  have he := first_support D.F D.x D.y 0
  have hf := (abs_le.mp (inner_abs H.at_anchor H.dy)).1
  change D.slack-_ = _+⟪grad D,_⟫ at he
  linarith only [he,hf,H.linear_first,H.fees 0 D.y]

lemma ya : fee D.F D.y 0≤(35000000+200*U₀)*D.coarse := by
  have hh : fee D.F D.y 0 = fee D.F D.y D.x-D.slack+
      ⟪tip D.F D.y-tip D.F 0,D.A-D.B⟫ := by
    rw [real_inner_comm (D.A-D.B) (tip D.F D.y-tip D.F 0)]
    simp only [fee,Ref.slack,tip,Ref.A,Ref.B,inner_sub_left,inner_sub_right]
    ring
  have hx : ‖(1+a) • D.e+grad D‖≤(16+U₀)*D.coarse := by
    have h := norm_add_le ((1+a) • D.e) (grad D)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [ap] : 0<1+a)] at h
    linarith only [h,H.at_anchor,mul_le_mul_of_nonneg_right au.le (norm_nonneg D.e),H.ea,H.rs,H.larger]
  have hz : ‖D.A-D.B‖≤108 := by linarith only [norm_sub_le D.A D.B,H.first,H.gb]
  rw [ystep D,inner_add_left] at hh
  have hn : 0≤D.slack := H.fees _ _
  linarith only [hh,hn,H.mid_balance,(abs_le.mp (inner_abs hx hz)).2,H.yb,H.cp,
    mul_nonneg up H.cp.le]

lemma yc : gap D.F D.h D.C D.y≤(70000000+200*U₀)*D.coarse := by
  have hh : gap D.F D.h D.C D.y=fee D.F D.y D.x+D.tail+
      ⟪D.C-D.B,tip D.F D.y-tip D.F D.x⟫ := by
    simp only [Ref.tail,gap,tip,Ref.B,fee,inner_sub_right,inner_sub_left]
    ring
  rw [yrow D,inner_sub_right,real_inner_smul_right,inner_sub_left D.C D.B D.gen,H.ca] at hh
  have hx : ‖D.C-D.B‖≤114 := by linarith only [norm_sub_le D.C D.B,H.gc,H.gb]
  linarith only [hh,H.yb,H.linear_last,(abs_le.mp (inner_abs hx H.at_anchor)).2,H.cp,
    mul_le_mul_of_nonneg_left H.gram ap.le,mul_le_mul_of_nonneg_right au.le H.cp.le,
    mul_nonneg up H.cp.le]

lemma field_bound : D.fieldCost≤factor*D.coarse := by
  have hh := H.debt_low
  rw [Ref.debt] at hh
  have ha := (mul_le_of_le_one_left (H.fees D.y 0) au.le).trans H.ya
  have hc := (mul_le_of_le_one_left (H.minor.gap_nn D.y) au.le).trans H.yc
  unfold factor
  linarith only [ha,hc,H.yb,hh,H.cp,mul_nonneg up H.cp.le]

theorem close_scale : D.coarse≤(1+factor)*D.r := by
  apply le_of_mul_le_mul_left _ H.cp
  linarith only [H.square,mul_le_mul_of_nonneg_left H.field_bound H.rp.le,
    mul_le_mul_of_nonneg_left H.larger H.rp.le]
end Shared

end PL01.Family.Coin.Noise.Growth
