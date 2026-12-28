import Family.XStep
/-! The planar adversarial readings use the next true gradient. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

theorem price_hits (C : Lag α) (H : Valid p ℓ) (he : 0 ≤ e)
    (hb : weighted p ℓ h α=(h*e)^2) : Hits p ℓ h e (price p ℓ h α) := by
  let r := price p ℓ h α
  obtain ⟨G,v,hp,hg,hn,⟨o,ho⟩,hv,hd⟩ := equal_path (C.range H) (adjusted α h)
  obtain ⟨K⟩ := center_exists C H hg
  let F := K.lowerModel H hg
  let x := fun i => Center.pull (G:=G) (α:=α) (v i)
  have hx (i : ℕ) : x i-α • F.g (x i)=v i := by
    change x i-α • K.g (x i)=v i
    rw [← K.center,sub_sub_cancel]
    exact K.right (v i)
  have hm (i : ℕ) : G.f (v i)=(1-α)*(F.f (x i)-α/2*‖F.g (x i)‖^2) := by
    rw [← hx i]; exact (K.relates H hg).val _
  have hv' (i : ℕ) : G.g (v i)=(1-α) • F.g (x i) := by
    rw [← hx i]; exact (K.relates H hg).vec _
  have ha := C.pos
  have ht := C.gap
  refine ⟨F,x,K.back_pl H hg hp,K.lower_support (H.hl'.trans H.hp') hg,K.back_nn H hg hn,?_,?_,?_⟩
  · refine ⟨Center.pull (G:=G) (α:=α) o,?_⟩
    change K.f _=0
    rw [Center.f,Center.g,K.right,ho,grad_zero G hn ho]
    simp
  · rw [hm] at hv
    linarith only [pos_of_mul_pos_right hv ht.le,mul_nonneg ha.le (sq_nonneg ‖F.g (x 0)‖)]
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := hd i
  have hs : ‖F.g (x (i+1))‖^2=r*‖F.g (x i)‖^2 := by
    rw [hv',hv',norm_smul,norm_smul,mul_pow,mul_pow _ ‖F.g (x i)‖,
      Real.norm_eq_abs,abs_of_pos ht,mul_left_comm (rate _ _ _)] at h₃
    exact mul_left_cancel₀ (pow_pos ht 2).ne' h₃
  constructor
  · have hs' : x (i+1)-(x i-h • F.g (x i))=α • F.g (x (i+1)) := by
      rw [← (K.relates H hg).step (x i) h,hx i,← h₁,← hx (i+1),sub_sub_cancel]
    unfold Step
    rw [hs',norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hs,← mul_assoc,mul_pow (|h| * e),mul_pow |h|,sq_abs,← mul_pow h,
      ← hb,weighted]
  · rw [hm,hm,hs,mul_left_comm (rate _ _ _)] at h₂
    unfold r price at *
    linarith only [mul_left_cancel₀ ht.ne' h₂]
end Relative
end PL01.Family
