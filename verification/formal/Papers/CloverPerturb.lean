import Papers.CloverLipschitz
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {p h b d h' b' d' : ℝ}
open scoped RealInnerProductSpace

def second (F : Smooth E) (h : ℝ) := (-h) • F.g 0
def result (F : Smooth E) (h b d : ℝ) :=
  second F h-b • F.g (second F h)-d • F.g 0

lemma policy_eq (F : Smooth E) (h b d : ℝ) :
    Oracle.query F (Dual.policy (h-1) b d) 2=result F h b d := by
  change -(1+(h-1)+d) • F.g 0+(-b) • F.g (-(1+(h-1)) • F.g 0)=_
  rw [show 1+(h-1)=h by ring]
  unfold result second
  module

def budget (h b d h' b' d' : ℝ) :=
  (1+|b'|)*|h'-h|+(1+h)*|b'-b|+|d'-d|

lemma step_change (H : Lift.convexPL p F) (h' h : ℝ) :
    ‖second F h'-second F h‖≤|h'-h| *radius F 0 := by
  rw [second,second,← sub_smul,norm_smul,Real.norm_eq_abs,show -h'- -h= -(h'-h) by ring,abs_neg]
  exact mul_le_mul_of_nonneg_left (grad H 0) (abs_nonneg _)

lemma second_grad (H : Lift.convexPL p F) (hh : 0≤h) :
    ‖F.g (second F h)‖≤(1+h)*radius F 0 := by
  have hs := step_change H h 0
  have hl := F.lip (second F h) 0
  simp only [sub_zero,show second F 0=0 by simp [second],abs_of_nonneg hh] at hs hl
  exact (norm_le_norm_sub_add _ (F.g 0)).trans (by linarith only [hl,hs,grad H 0])

theorem displacement (H : Lift.convexPL p F) (hh : 0≤h) (b d h' b' d' : ℝ) :
    ‖result F h' b' d'-result F h b d‖≤budget h b d h' b' d'*radius F 0 := by
  let u := second F h'-second F h
  let v := b' • (F.g (second F h')-F.g (second F h))
  let w := (b'-b) • F.g (second F h)
  let z := (d'-d) • F.g 0
  have he : result F h' b' d'-result F h b d=u-v-w-z := by
    unfold result u v w z;module
  have hu : ‖u‖≤|h'-h| *radius F 0 := step_change H h' h
  have hv : ‖v‖≤|b'| *(|h'-h| *radius F 0) := by
    rw [show ‖v‖=|b'| *‖F.g (second F h')-F.g (second F h)‖ by
      unfold v;rw [norm_smul,Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_left ((F.lip _ _).trans hu) (abs_nonneg _)
  have hw : ‖w‖≤|b'-b| *((1+h)*radius F 0) := by
    unfold w;rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (second_grad H hh) (abs_nonneg _)
  have hz : ‖z‖≤|d'-d| *radius F 0 := by
    unfold z;rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (grad H 0) (abs_nonneg _)
  rw [he,budget]
  linarith only [hu,hv,hw,hz,norm_sub_le u v,norm_sub_le (u-v) w,norm_sub_le (u-v-w) z]

end PL01.Family.TwoQuery.Slate.Decimals
