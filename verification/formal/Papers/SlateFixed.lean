import Papers.SlateShrink
open Filter Set Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E} {u v : E}
variable {z t : ℂ} {R : ℝ}

open Function Classical
namespace Shrink
variable [CompleteSpace E] (H : Shrink f)
include H
lemma shifted (hv : ‖v‖≤1/4) :
    ∃ u : E,‖u‖≤1/2 ∧ f u+v=u := by
  let b := closedBall (0:E) (1/2)
  let g := fun u => f u+v
  have hc : IsComplete b := isClosed_closedBall.isComplete
  have hm : MapsTo g b b := by
    intro x hx
    rw [show b=closedBall (0:E) (1/2) from rfl,mem_closedBall,dist_zero_right] at hx ⊢
    exact (norm_add_le ..).trans (by linarith [H.limit x (by linarith)])
  have hp : ContractingWith (1/2) (MapsTo.restrict g b b hm) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val+v) (f y.val+v)≤((↑(1/2:ℝ≥0)):ℝ)*dist x.val y.val
    rw [dist_add_right,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact H.distance (mem_closedBall_zero_iff.mp x.property) (mem_closedBall_zero_iff.mp y.property)
  obtain ⟨u,hu,hf,_⟩ := ContractingWith.exists_fixedPoint' hc hm hp
    (show (0:E)∈b by simp [b]) (edist_ne_top _ _)
  exact ⟨u,mem_closedBall_zero_iff.mp hu,hf⟩

lemma exists_fixed : ∃ u : E,‖u‖≤1/2 ∧ f u=u := by
  obtain ⟨u,hu,he⟩ := H.shifted (v:=0) (by simp)
  exact ⟨u,hu,by rwa [add_zero] at he⟩

omit H in
def solve (f : E → E) := if h : ∃ u : E,‖u‖≤1/2 ∧ f u=u then h.choose else 0

lemma solved : ‖solve f‖≤1/2 ∧ f (solve f)=solve f := by
  rw [solve,dite_eq_left H.exists_fixed]
  exact H.exists_fixed.choose_spec
lemma tight : ‖solve f‖≤1/8 := (congrArg norm H.solved.2.symm).le.trans
  (H.limit _ (H.solved.1.trans (by norm_num)))

lemma iterate (n : ℕ) : ‖f^[n] 0‖≤1/2 ∧ dist (solve f) (f^[n] 0)≤(1/2:ℝ)^n := by
  induction n with
  | zero =>
    simp only [iterate_zero_apply,norm_zero,dist_zero_right,pow_zero]
    exact ⟨by norm_num,H.solved.1.trans (by norm_num)⟩
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ']
    refine ⟨(H.limit _ (ih.1.trans (by norm_num))).trans (by norm_num),?_⟩
    have he := H.distance H.solved.1 ih.1
    rw [H.solved.2] at he
    exact he.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))
end Shrink

end PL01.Family.TwoQuery.Slate
