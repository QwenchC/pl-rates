import Papers.GustTerminal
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

lemma fee_move (F : Smooth E) {x y z : E} (hb : ‖y-x‖≤1000*r)
    (hn : ‖tip F y-tip F z‖≤1500) (hr : 0≤r) (hu : r≤1) :
    fee F z x≤fee F z y+2000000*r := by
  have hh := inner_abs ((neg_lip F y x).trans hb) hn
  have he := fee_cap F y x
  have hm := pow_le_pow_left₀ (norm_nonneg _) hb 2
  nlinarith only [first_support F x y z,he,hm,(abs_le.mp hh).2,
    mul_le_of_le_one_right hr hu]

namespace Perturbed
variable (F : Perturbed D t f) (H : Base D) (ht : t≤2*D.coarse)
include F H ht

omit F in
lemma row_change (ha : 0≤ t) : ‖D.row t-D.x‖≤32*D.coarse := by
  rw [Ref.row,Ref.x,add_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  linarith only [ht,mul_le_mul_of_nonneg_left H.gen_norm ha]

lemma grad_change : ‖D.slopeB t-D.B‖≤32*D.coarse :=
  (neg_lip D.F _ _).trans (row_change H ht F.pos)

lemma exit_change : ‖D.exit t f-D.out‖≤728*D.coarse := by
  have h : ‖f-D.f‖≤200*D.coarse := by
    linarith only [norm_sub_le f D.f,F.err H,H.eb,H.rs,H.larger]
  have hx : D.exit t f-D.out =
      t • D.gen + W • ((D.slopeB t-D.B)+(f-D.f)) := by
    rw [Ref.exit,Ref.out,Ref.readB]
    module
  rw [hx]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg F.pos,abs_of_pos wp]
  have he := mul_le_mul_of_nonneg_right Wu (norm_nonneg ((D.slopeB t-D.B)+(f-D.f)))
  linarith only [he,norm_add_le (D.slopeB t-D.B) (f-D.f),F.grad_change H ht,h,
    mul_le_mul_of_nonneg_left H.gen_norm F.pos,ht]

lemma variation : D.trialCost t f≤2*D.fieldCost+4000000*D.coarse := by
  have h₁ : ‖tip D.F D.x-tip D.F D.y‖≤1500 := by
    have h : ‖D.x‖≤80 := by simpa using H.row_norm (t:=0) (by norm_num)
    have h' : ‖tip D.F D.x‖≤180 := by
      rw [tip]
      have hh : ‖negGrad D.F D.x‖≤100 := H.gb
      linarith only [norm_add_le D.x (negGrad D.F D.x),h,hh]
    linarith only [norm_sub_le (tip D.F D.x) (tip D.F D.y),h',H.ty]
  have h₂ : ‖tip D.F D.out-tip D.F D.y‖≤1500 := by
    apply (norm_sub_le _ _).trans
    rw [tip]
    have h : ‖negGrad D.F D.out‖≤710 := H.gc0
    linarith only [norm_add_le D.out (negGrad D.F D.out),H.out_norm,h,H.ty]
  have h₃ : ‖D.x-D.row t‖≤1000*D.coarse := by
    rw [norm_sub_rev]
    linarith only [row_change H ht F.pos,H.cp]
  have h₄ : ‖D.out-D.exit t f‖≤1000*D.coarse := by
    rw [norm_sub_rev]
    linarith only [F.exit_change H ht,H.cp]
  have e₁ := fee_move D.F h₃ h₁ H.cp.le H.cu
  have e₂ := fee_move D.F h₄ h₂ H.cp.le H.cu
  have hh : D.trialCost t f≤D.fieldCost+4000000*D.coarse := by
    rw [Ref.fieldCost,Ref.trialCost,Ref.trialCost,Ref.row_zero,Ref.exit_zero]
    linarith only [e₁,mul_le_mul_of_nonneg_left e₂ ap.le,
      mul_le_mul_of_nonneg_right au.le H.cp.le]
  linarith only [hh,H.tc_nn]

lemma gram (hl : D.coarse≤ t) : ⟪D.B,D.gen⟫≤26000000*D.coarse := by
  have he := H.path (by norm_num : (0:ℝ)≤4000000)
    (Base.field_test D t f) (F.variation H ht)
  have hh : t*⟪D.slopeB t,D.gen⟫ ≤ 25000000*D.coarse^2 := by
    linarith only [he,F.telescoped H,H.rsq,H.fees 0 (D.row t),
      H.fees (D.row t) (D.exit t f),F.level,sq_nonneg D.coarse]
  have hv := inner_abs (F.grad_change H ht) H.gen_norm
  rw [inner_sub_left] at hv
  have ht' := H.cp.trans_le hl
  apply le_of_mul_le_mul_left _ ht'
  linarith only [hh,mul_le_mul_of_nonneg_left (abs_le.mp hv).1 ht'.le,
    mul_le_mul_of_nonneg_left hl H.cp.le,sq_nonneg D.coarse]
end Perturbed

end PL01.Family.Coin.Noise.Growth
