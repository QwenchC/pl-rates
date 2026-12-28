import Papers.SeedPlan
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

lemma grow (m : Model q.D F) (g : Good q) (x : E) {c a : ℝ} (hc : 0 ≤ c)
    (h₁ : c-1 ≤ a) (h₂ : 1 ≤ a) :
    ‖negGrad F (x+c • negGrad F x)‖ ≤ a*‖negGrad F x‖ := by
  let A := negGrad F x
  let B := negGrad F (x+c • A)
  have hw : ‖B-A‖^2 ≤ ⟪A-B,x+c • A-x⟫ := m.coco g.hp _ _
  rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_left,
    real_inner_self_eq_norm_sq,norm_sub_sq_real] at hw
  have h : ‖B+((c-2)/2) • A‖ ≤ c/2*‖A‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [hw]
  have hz := norm_sub_le (B+((c-2)/2) • A) (((c-2)/2) • A)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hz
  have he : |(c-2)/2| ≤ a-c/2 := by rw [abs_le]; constructor <;> linarith
  change ‖B‖ ≤ a*‖A‖
  linarith only [h,hz,mul_le_mul_of_nonneg_right he (norm_nonneg A)]

lemma along (m : Model q.D F) (g : Good q) {d : ℝ} (hd : d ∈ Icc 0 q.a)
    (ha : negGrad F 0=A) :
    ‖negGrad F ((1+d) • A)‖ ≤ ‖A‖ ∧
    F.f 0-2.208*‖A‖^2 ≤ credit F ((1+d) • A) := by
  have hh := grow m g 0 (c:=1+d) (a:=1) (by linarith only [hd.1])
    (by linarith only [hd.2,g.a.2]) le_rfl
  rw [ha,zero_add,one_mul] at hh
  have h := m.1 0 ((1+d) • A)
  rw [sub_zero,show F.g 0= -A by rw [←ha,negGrad,neg_neg],inner_neg_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  refine ⟨hh,?_⟩
  rw [credit,real_inner_self_eq_norm_sq]
  linarith only [h,pow_le_pow_left₀ (norm_nonneg _) hh 2,
    mul_le_mul_of_nonneg_right (show d ≤ 0.708 by linarith only [g.a.2,hd.2]) (sq_nonneg ‖A‖)]

lemma next_bound (m : Model q.D F) (g : Good q) {y : E} {i c b r : ℝ}
    (hy : negGrad F (i • A)=y) (hb : b ∈ Icc 2 2.415) (hc : 0 ≤ c-i)
    (hr : c-i ≤ r) :
    ‖negGrad F (c • A+b • y)‖ ≤ 1.415*‖y‖+r*‖A‖ := by
  have hv := grow m g (i • A) (c:=b) (a:=1.415) (by linarith only [hb.1])
    (by linarith only [hb.2]) (by norm_num)
  rw [hy] at hv
  have hw := ng_lip F (c • A+b • y) (i • A+b • y)
  rw [add_sub_add_right_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at hw
  have hz := norm_sub_le_norm_sub_add_norm_sub (negGrad F (c • A+b • y)) (negGrad F (i • A+b • y)) 0
  rw [sub_zero,sub_zero] at hz
  linarith only [hw,hv,hz,mul_le_mul_of_nonneg_right hr (norm_nonneg A)]

end Coin.Seeds
end PL01.Family
