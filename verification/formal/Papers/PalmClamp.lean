import Papers.PalmStart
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

def diff (X : E) (c r : ℝ) :=
  aff (origin f.A) (f.base X c 0 r)-aff (f.top r) (f.base X c 0 r)
def choice (X : E) (c r : ℝ) := max 0 (min 1 (f.diff X c r/(c*‖f.A-f.T r‖^2)))

lemma unit (X : E) (c r : ℝ) : f.choice X c r ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
lemma continuous_choice (X : E) (hc : 0 < c) :
    ContinuousOn (f.choice X c) (Icc 0 q.R) := by
  have ht : Continuous f.T := by unfold Frame.T;fun_prop
  have hd : Continuous (fun r => f.diff X c r) := by
    simp only [diff,aff,base,tip,Frame.mix,top]
    fun_prop
  have hv : ContinuousOn (fun r => f.diff X c r/(c*‖f.A-f.T r‖^2)) (Icc 0 q.R) :=
    hd.continuousOn.div (by fun_prop) (fun _ hr => mul_ne_zero hc.ne'
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (f.nonzero hr))))
  exact continuousOn_const.sup (continuousOn_const.inf hv)

lemma diff_eq (X : E) (c i r : ℝ) :
    aff (origin f.A) (f.base X c i r)-aff (f.top r) (f.base X c i r)=
      f.diff X c r-i*(c*‖f.A-f.T r‖^2) := by
  rw [diff,←real_inner_self_eq_norm_sq]
  simp only [aff,origin,top,base,tip,Frame.mix,inner_add_right,real_inner_smul_right,
    inner_sub_right,inner_sub_left]
  ring

lemma active (hc : 0 < c) (hr : r ∈ Icc (0:ℝ) q.R) (hi : i=f.choice X c r) :
    aff (origin f.A) (f.base X c i r) ≤ f.pay (f.base X c i r) i r ∧
    aff (f.top r) (f.base X c i r) ≤ f.pay (f.base X c i r) i r := by
  have hu : i ∈ Icc (0:ℝ) 1 := hi.symm ▸ f.unit X c r
  have hk := clip_sign (x:=f.diff X c r) (mul_pos hc
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (f.nonzero hr)))) hi
  have he := f.diff_eq X c i r
  rw [pay,plane,combine]
  constructor
  · rcases hu.2.eq_or_lt with ha|ha
    · rw [ha];ring_nf;exact le_rfl
    have hp : aff (origin f.A) (f.base X c i r) ≤ aff (f.top r) (f.base X c i r) := by
      linarith only [he,hk.1 ha]
    linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu.2)]
  · rcases hu.1.eq_or_lt with ha|ha
    · rw [←ha];ring_nf;exact le_rfl
    have hp : aff (f.top r) (f.base X c i r) ≤ aff (origin f.A) (f.base X c i r) := by
      linarith only [he,hk.2 ha]
    linarith only [mul_le_mul_of_nonneg_left hp hu.1]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
