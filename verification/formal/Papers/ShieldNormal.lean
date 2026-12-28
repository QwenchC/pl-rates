import Papers.ShieldSolution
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
namespace Arena
variable (f : Arena E q ε ω R)

lemma radial (hc : c ∈ Ioc (0:ℝ) 1) (hy : Y=f.tip X U c)
    (he : c < 1 → ‖Y-f.A‖=R) : f.normal X Y U := by
  intro T ht _
  have hm : c • (X-Y+U)=(1-c) • (Y-f.A) := by rw [hy,tip];module
  apply nonpos_of_mul_nonpos_right _ hc.1
  rw [←real_inner_smul_left,hm,real_inner_smul_left]
  rcases hc.2.eq_or_lt with h|h
  · rw [h,sub_self,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.2)
  have hh := (abs_le.mp (abs_real_inner_le_norm (Y-f.A) (T-f.A))).2
  rw [he h] at hh
  rw [show T-Y=T-f.A-(Y-f.A) by abel,inner_sub_right,real_inner_self_eq_norm_sq,he h]
  linarith only [hh,mul_le_mul_of_nonneg_left ht f.room.pos.le]

lemma preceding (hc : c ∈ Ioc (0:ℝ) 1) (hV : ⟪f.A,V⟫=0) (hl : l ≤ 0)
    (he : c < 1 → ‖c • V‖=R) : f.normal (l • f.A+V) (f.A+c • V) f.A := by
  have hh : f.normal V (f.A+c • V) f.A :=
    f.radial hc (by simp [tip]) (fun h => by rw [add_sub_cancel_left,he h])
  intro T ht hu
  rw [show l • f.A+V-(f.A+c • V)+f.A=l • f.A+(V-(f.A+c • V)+f.A) by abel,
    inner_add_left,real_inner_smul_left,inner_sub_right,inner_add_right,
    real_inner_smul_right,hV,mul_zero,add_zero]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hl (sub_nonneg.mpr hu)) (hh _ ht hu)

lemma start_site : f.Site f.A 1 0 := by
  simpa using f.at_anchor f.small0 le_rfl
    (by simpa using f.law.ep.le : 0*q.x ≤ ε) (by simpa using f.room.pos.le)

lemma build_model (hd : 0<δ) (he : δ^2=ε) : ∃ F : Smooth E, f.ModelAt δ F := by
  obtain ⟨F,hF,hS⟩ := f.build hd he f.start_site.legal
  exact ⟨F,hd,he,hF,hS⟩

lemma start_at (h : f.ModelAt δ F) : F.f 0=1 ∧ F.g 0= -(δ • f.A) := by
  have he : f.normal 0 f.A (f.mix 1 0) := by
    intro T _ _
    simp [Frame.mix]
  have hv := h.hit f.start_site he
  have ha : f.pay f.A 1 0= -q.x/2 := by simpa using f.center_pay f.small0
  rw [ha,level,smul_zero,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    h.eq,←real_inner_self_eq_norm_sq,f.axes.aa] at hv
  exact ⟨by linarith only [hv.1],hv.2⟩

end Arena

end Arc.Shield

end Coin.Trails
end PL01.Family
