import Family.WRay
/-! Joint convexity with a remainder on the entire closed upper half-plane. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
theorem support_global (H : Valid p ℓ) (h : ℝ) (hw : 0≤w) :
    ∃ x y : ℝ, ∀ (k : ℝ) (v : ℝ), 0≤v →
      ballCost p ℓ h w+x*(k-h)+y*(v-w)+penalty p (k-h) (v-w) ≤ ballCost p ℓ k v := by
  rcases le_or_gt h 0 with hh|hh
  · refine ⟨-2*(1-h+w),2*(1-h+w),?_⟩
    intro k v hv
    rw [ballCost,ite_eq_left hh]
    apply le_trans _ (ballCost_lower H hv k)
    linarith only [penalty_unit H (k-h) (v-w)]
  obtain ⟨r,C,η,hr,J⟩ := all_floor H hh.le (div_nonneg hw hh.le)
  rw [mul_div_cancel₀ _ hh.ne'] at J
  have hc : ballCost p ℓ h w=r^2 := by rw [ballCost,ite_eq_right hh.not_ge,hr]
  refine ⟨-2*η*r*C,2*η*r,?_⟩
  intro k v hv
  rw [hc]
  apply le_trans _ (J.global H hh hw hc k hv)
  exact le_of_eq (by unfold rise;ring)

lemma blend (p h k u v x y f : ℝ) (hs : a+b=1) :
    let m := a*h+b*k
    let n := a*u+b*v
    a*(f+x*(h-m)+y*(u-n)+penalty p (h-m) (u-n)) +
    b*(f+x*(k-m)+y*(v-n)+penalty p (k-m) (v-n)) =
    f+a*b*penalty p (h-k) (u-v) := by
  intro m n
  have he : b=1-a := by linarith only [hs]
  unfold m n
  rw [show h-(a*h+b*k)=b*(h-k) by rw [he];ring,
    show u-(a*u+b*v)=b*(u-v) by rw [he];ring,
    show k-(a*h+b*k)=(-a)*(h-k) by rw [he];ring,
    show v-(a*u+b*v)=(-a)*(u-v) by rw [he];ring,penalty_scaling,penalty_scaling,he]
  ring

/-- No restriction on the signed steps. Both independent displacement radii are nonnegative. -/
theorem joint_all (H : Valid p ℓ) (h k : ℝ) (hu : 0≤u) (hv : 0≤v)
    (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    ballCost p ℓ (a*h+b*k) (a*u+b*v)+a*b*penalty p (h-k) (u-v) ≤
    a*ballCost p ℓ h u+b*ballCost p ℓ k v := by
  obtain ⟨x,y,hf⟩ := support_global H (a*h+b*k) (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))
  have ht := add_le_add (mul_le_mul_of_nonneg_left (hf h u hu) ha)
    (mul_le_mul_of_nonneg_left (hf k v hv) hb)
  rwa [blend _ _ _ _ _ _ _ _ hs] at ht

theorem fixed_all (H : Valid p ℓ) (h k : ℝ) (he : 0≤e) (he' : e≤1)
    (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    factorSq p ℓ (a*h+b*k) e+p^2*(a*b)*(1-e)^2*(h-k)^2 ≤
    a*factorSq p ℓ h e+b*factorSq p ℓ k e := by
  have hv := joint_all H h k (mul_nonneg (abs_nonneg h) he) (mul_nonneg (abs_nonneg k) he) ha hb hs
  rw [ballCost_rel H he,ballCost_rel H he] at hv
  apply le_trans _ hv
  apply add_le_add
  · rw [← ballCost_rel H he (a*h+b*k)]
    apply ballCost_mono H (mul_nonneg (abs_nonneg _) he)
    have hx := abs_add_le (a*h) (b*k)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at hx
    rw [← mul_assoc,← mul_assoc b,← add_mul]
    exact mul_le_mul_of_nonneg_right hx he
  have hy : |(|h|-|k|)|≤|h-k| := by
    simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le h k
  have hx : (1-e)*|h-k| ≤ |h-k|-|(|h| *e-|k| *e)| := by
    rw [← sub_mul,abs_mul,abs_of_nonneg he]
    linarith only [mul_le_mul_of_nonneg_right hy he]
  have ht := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr he') (abs_nonneg (h-k))) hx 2
  rw [mul_pow,sq_abs] at ht
  unfold penalty
  rw [mul_comm (p^2) (a*b),mul_assoc,mul_assoc (a*b),mul_assoc,← mul_assoc a b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (mul_nonneg ha hb)

end Relative
end PL01.Family
