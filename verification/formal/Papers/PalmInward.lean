import Papers.ShieldRadius
import Papers.PalmPay
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

include f in
lemma tall : 4/ε ≤ R := by
  have he := f.law.ep
  have ht := f.room.tall
  unfold scale at ht
  rw [div_le_iff₀ he]
  rw [←mul_div_assoc,div_le_iff₀ he] at ht
  linarith only [ht]

lemma grip (hy : ‖f.hidden Y‖ ≤ scale ε) (hn : R/2 ≤ ‖Y-f.A‖) :
    10*scale ε ≤ (ω/R)*‖f.spill Y‖^2 := by
  have ht := f.room.tall
  have hr := f.room.pos
  have hl : 0 ≤ scale ε := (norm_nonneg _).trans hy
  have hh : R^2/5 ≤ ‖f.spill Y‖^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hn 2,sq_nonneg R,f.pythagoras Y,
      pow_le_pow_left₀ (norm_nonneg _) hy 2,pow_le_pow_left₀ (by positivity) ht 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (div_nonneg f.law.pos.le hr.le))
  rw [show ω/R*(R^2/5)=ω*R/5 by field_simp]
  linarith only [f.room.wide,hl]

lemma spill_dot (Y : E) (d e k u : ℝ) :
    ⟪f.spill Y,ε • (line ε d e Y (f.push Y) (f.stepVec k) u-Y)⟫=
    -e*(1-u^2)*(ω/R)*‖f.spill Y‖^2 := by
  rw [real_inner_comm _ (f.spill Y),real_inner_smul_left,inner_sub_left,
    line,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    push,inner_sub_left,real_inner_smul_left,stepVec,bend,f.pure f.residual,
    Frame.speed,drift,f.pure f.residual,real_inner_self_eq_norm_sq]
  have he:=f.law.ep
  field_simp
  ring

lemma dot_bound (hy : ‖f.hidden Y‖ ≤ scale ε) (hn : R/2 ≤ ‖Y-f.A‖)
    (hu : u ∈ Icc (0:ℝ) 1) (he : 1/2 ≤ e)
    (hv : ‖ε • (line ε d e Y (f.push Y) (f.stepVec k) u-Y)‖^2 ≤ (1-u)^2*2) :
    ⟪Y-f.A,ε • (line ε d e Y (f.push Y) (f.stepVec k) u-Y)⟫ ≤ -(1-u)/ε := by
  let J := ε • (line ε d e Y (f.push Y) (f.stepVec k) u-Y)
  have hs := sub_nonneg.mpr hu.2
  have hv' : ‖J‖ ≤ 2*(1-u) := le_of_sq_le_sq (by
    change ‖J‖^2 ≤ _ at hv
    linarith only [hv,sq_nonneg (1-u)]) (by positivity)
  have ha := (abs_le.mp (abs_real_inner_le_norm (f.hidden Y) J)).2.trans
    (mul_le_mul hy hv' (norm_nonneg _) (by have := f.law.ep;unfold scale;positivity))
  have hb := f.grip hy hn
  have hu' : 1-u ≤ 1-u^2 := by nlinarith only [hu.1,hu.2]
  have h₀ : 0 ≤ scale ε := (norm_nonneg _).trans hy
  have hh := mul_le_mul (mul_le_mul he hu' hs (by linarith only [he]))
    hb (by positivity) (mul_nonneg (by linarith only [he]) (hs.trans hu'))
  have hk : ⟪Y-f.A,J⟫=⟪f.hidden Y,J⟫+⟪f.spill Y,J⟫ := by
    rw [←inner_add_left,show f.hidden Y+f.spill Y=Y-f.A by unfold spill;abel]
  have hm : ⟪f.spill Y,J⟫= -e*(1-u^2)*(ω/R)*‖f.spill Y‖^2 := f.spill_dot _ _ _ _ _
  change ⟪Y-f.A,J⟫ ≤ _
  have hf : -(1-u)/ε= -(1-u)*scale ε/1000 := by unfold scale;ring
  linarith only [ha,hh,hk,hm,hf,mul_nonneg hs h₀]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
