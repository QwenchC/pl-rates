import Papers.CapNumbers
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

lemma left_reg : Region leftA := by
  unfold Region leftA
  exact ⟨by norm_num,by linarith [pi_gt_three]⟩
lemma right_reg : Region rightA := by
  unfold Region rightA
  exact ⟨by norm_num,by linarith [pi_gt_three]⟩
lemma left_angle : C leftA<1 := by
  rw [C,div_lt_iff₀ (sq_pos_of_pos left_reg.s)]
  have h1 := mul_le_mul leftA_cos leftA_sin (by norm_num) left_reg.c
  have h2 := pow_le_pow_left₀ (by norm_num) leftA_sin 2
  linarith only [h1,h2,show leftA=1.206005571956762671262 from rfl]
lemma right_angle : 1<C rightA := by
  rw [C,lt_div_iff₀ (sq_pos_of_pos right_reg.s)]
  have h1 := mul_le_mul rightA_cos rightA_sin right_reg.s.le (by norm_num)
  have h2 := pow_le_pow_left₀ right_reg.s.le rightA_sin 2
  linarith only [h1,h2,show rightA=1.206005571956762671265 from rfl]

lemma root_exists : ∃ θ, Region θ ∧ C θ=1 ∧ θ∈Ioo leftA rightA := by
  have hsub : Icc leftA rightA⊆Ioc (0:ℝ) (π/2) := fun t ht =>
    ⟨left_reg.pos.trans_le ht.1,ht.2.trans right_reg.2⟩
  have hc : ContinuousOn C (Icc leftA rightA) := fun t ht =>
    (Region.der (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨θ,hθ,hh⟩ := intermediate_value_Icc
    (show leftA≤rightA by norm_num [leftA,rightA]) hc
    (show (1:ℝ)∈Icc _ _ from ⟨left_angle.le,right_angle.le⟩)
  exact ⟨θ,hsub hθ,hh,lt_of_le_of_ne hθ.1 (fun h => left_angle.ne (h.symm ▸ hh : C leftA=1)),
    lt_of_le_of_ne hθ.2 (fun h => right_angle.ne (by rw [← h,hh]))⟩

def criticalAngle := root_exists.choose
def criticalError := cos criticalAngle
lemma solution : Region criticalAngle ∧ C criticalAngle=1 ∧ criticalAngle∈Ioo leftA rightA :=
  root_exists.choose_spec

theorem critical_digits :
    0.35675382578647846397<criticalError ∧ criticalError<0.35675382578647846398 := by
  have ht := solution
  exact ⟨rightA_cut.trans (cos_lt_cos_of_nonneg_of_le_pi ht.1.pos.le right_reg.lt.le ht.2.2.2),
    (cos_lt_cos_of_nonneg_of_le_pi left_reg.pos.le ht.1.lt.le ht.2.2.1).trans leftA_cut⟩

lemma equation (H : Region θ) :
    C θ=1 ↔ θ=sin θ*(sin θ+cos θ) := by
  rw [C,div_eq_iff (sq_pos_of_pos H.s).ne']
  constructor <;> intro h <;> linarith only [h]
theorem critical_unique : ∃! θ : ℝ,θ∈Ioo 0 (π/2) ∧ θ=sin θ*(sin θ+cos θ) := by
  refine ⟨criticalAngle,⟨⟨solution.1.1,solution.2.2.2.trans_le right_reg.2⟩,
    (equation solution.1).mp solution.2.1⟩,?_⟩
  rintro t ⟨ht,he⟩
  have h : Region t := ⟨ht.1,ht.2.le⟩
  exact C_strict.injOn h solution.1 (((equation h).mpr he).trans solution.2.1.symm)

end PL01.Family.Relative.Threshold
