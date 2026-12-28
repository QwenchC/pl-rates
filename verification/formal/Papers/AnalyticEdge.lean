import Papers.ReadControl
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Saturated
variable {q : ℝ} {o : E} {N : ℕ}

def analyticRatios (p ℓ h e : ℝ) (N : ℕ) : Set ℝ :=
  {r | ∃ (G : Smooth Plane) (V : ℕ → Plane), Gauss.Good G p ℓ ∧ 0<G.f (V 0) ∧
    (∀ i<N, Step G.g h e (V i) (V (i+1))) ∧ r=G.f (V N)/G.f (V 0)}

lemma exact_member (H : Valid p ℓ) (he : 0≤e) (hs : p ≤ s) (hs' : s≤1)
    (ht : |t-1|≤e) (h : ℝ) (N : ℕ) :
    ((1-h*t*s)^2)^N∈analyticRatios p ℓ h e N := by
  obtain ⟨G,x,hp,hg,hn,ho,ha,hx,hv⟩ := Gauss.quadratic (h:=h*t) (N:=N) H hs hs'
  let V := fun i : ℕ => (step G (h*t))^[i] x
  refine ⟨G,V,⟨hp,hg,hn,ho,ha⟩,hx,fun i _ => (step_iff G.g he).mpr ?_,hv⟩
  refine ⟨t • G.g (V i),?_,by unfold V; rw [Function.iterate_succ_apply',step,smul_smul]⟩
  rw [show t • G.g (V i)-G.g (V i)=(t-1) • G.g (V i) by module,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

lemma edge_l (H : Valid p ℓ) (he : 0≤e) (h : ℝ) (N : ℕ) :
    ((left p h e)^2)^N∈analyticRatios p ℓ h e N :=
  exact_member H he le_rfl H.hp' (t:=1-e)
    (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg he]) h N

lemma edge_r (H : Valid p ℓ) (he : 0≤e) (h : ℝ) (N : ℕ) :
    ((right h e)^2)^N∈analyticRatios p ℓ h e N := by
  rw [show right h e= -(1-h*(1+e)*1) by unfold right; ring,neg_sq]
  exact exact_member H he H.hp' le_rfl (by rw [add_sub_cancel_left,abs_of_nonneg he]) h N

lemma radial (H : Valid p ℓ) (he : 0≤e) (h : ℝ) (N : ℕ) :
    ((amp h e)^2)^N∈analyticRatios p ℓ h e N := by
  unfold amp
  rcases le_or_gt h 0 with hh|hh
  · rw [abs_of_nonpos hh,abs_of_nonneg (by linarith only [hh] : 0≤1-h),
      show 1-h+ -h*e=1-h*(1+e)*1 by ring]
    exact exact_member H he H.hp' le_rfl (by rw [add_sub_cancel_left,abs_of_nonneg he]) h N
  rw [abs_of_pos hh]
  rcases le_or_gt h 1 with hm|hm
  · rw [abs_of_nonneg (sub_nonneg.mpr hm),show 1-h+h*e=1-h*(1-e)*1 by ring]
    exact exact_member H he H.hp' le_rfl
      (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg he]) h N
  rw [abs_of_neg (sub_neg.mpr hm),show -(1-h)+h*e=right h e by unfold right; ring]
  exact edge_r H he h N

end Relative.Return
end PL01.Family
