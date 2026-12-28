import Papers.GapLift
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h t r a b z d q u v w η α : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F G G₁ : Smooth E} {x y y₂ V : E} {N : ℕ} {X : ℕ → E}

open ScalePath Saturated Choice

def Fee (F : Smooth E) (y v : E) :=
  2*F.f y+2*⟪F.g y,v⟫+‖v‖^2-2*F.f (y+v)
def DF (F : Smooth E) (y v : E) := F.g y+v-F.g (y+v)

variable (F y)
lemma fee_lower (u v : E) :
    Fee F y v+2*⟪DF F y v,u-v⟫≤Fee F y u := by
  have h := upper_quad F (y+v) (y+u)
  rw [show y+u-(y+v-F.g (y+v))=F.g (y+v)+(u-v) by abel,norm_add_sq_real] at h
  have h' := norm_add_sq_real v (u-v)
  rw [add_sub_cancel] at h'
  rw [Fee,Fee,DF,inner_sub_left,inner_add_left,inner_sub_right (F.g y)]
  linarith only [h,h']

lemma fee_upper (hf : Strong F κ.lower) (u v : E) :
    Fee F y u≤Fee F y v+2*⟪DF F y v,u-v⟫+(1-κ.lower)*‖u-v‖^2 := by
  have h := hf (y+v) (y+u)
  rw [add_sub_add_left_eq_sub] at h
  have h' := norm_add_sq_real v (u-v)
  rw [add_sub_cancel] at h'
  rw [Fee,Fee,DF,inner_sub_left,inner_add_left,inner_sub_right (F.g y)]
  linarith only [h,h']

lemma fee_nn (hf : Strong F κ.lower) (v : E) : κ.n*‖DF F y v‖^2≤Fee F y v := by
  have h := slack_nn hf (upper_quad F y) (y+v)
  rw [slack,show y+v-(y-F.g y)=F.g y+v by abel,← neg_sub (F.g y+v) (F.g (y+v)),norm_neg,
    norm_add_sq_real] at h
  rw [Fee,DF]
  linarith only [h]

lemma n_inv (κ : Param) : (1-κ.lower)*κ.n^2=κ.n := by
  have hm := κ.npos
  change (1-(-κ.m/κ.n))*κ.n^2=κ.n
  field_simp
  unfold Param.n
  ring

lemma interpolate_fee (v : E) (hz : Fee F y v ≤ 0) (ht : t∈Icc (0:ℝ) 1) :
    Fee F y (t • v)≤0 := by
  have h1 := fee_lower F y v (t • v)
  have h2 := fee_lower F y 0 (t • v)
  rw [show Fee F y 0=0 by simp [Fee],zero_sub,inner_neg_right,real_inner_smul_right] at h2
  rw [inner_sub_right,real_inner_smul_right] at h1
  linarith only [mul_le_mul_of_nonneg_left (h1.trans hz) ht.1,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht.2)]

end Relative.Search
end PL01.Family
