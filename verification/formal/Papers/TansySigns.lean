import Papers.TansySolution
import Papers.TansyMidSign
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Upper
theorem starts : Switch readsep (-1/256) (129/256) 0 := by
  have h : Rising readsep (-1/256) (129/256) := by
    apply rises (fun _ ht => readsep_an ht)
    intro x hx
    have hh : 0<readsep x ∨ 0<deriv readsep x := (regular hx).sep_posOrUp
    exact hh.imp_right Or.inr
  exact h.switch ⟨by norm_num,by norm_num⟩ Start.difference_zero

lemma step_positive (hw : w∈Ioc (0:ℝ) (1/2)) : 0<(shape w).separation := by
  have H := good hw
  have he : 0<(atE path w).sep := starts.right w ⟨by linarith [hw.1],by linarith [hw.2]⟩ hw.1
  have hh := H.separation.trans_gt (mul_pos (sq_pos_of_pos H.pos) he)
  exact pos_of_mul_pos_right hh H.ea.le
end Upper

lemma step_low (he : e∈Ioc (0:ℝ) Alpha.mark) (hl : e<Alpha.mark) :
    (firstHalf e).separation<0 := by
  rw [firstHalf]
  split
  next h => exact Delta.step_negative ⟨he.1,h⟩
  next h =>
    split
    next h' => exact Gamma.step_negative ⟨le_of_not_ge h,h'⟩
    next h' =>
      rw [midShape]
      split
      next h'' => exact Beta.step_negative ⟨le_of_not_ge h',h''⟩
      next h'' =>
        have hc : e∈Icc Beta.mark (1:ℝ) :=
          ⟨le_of_not_ge h'',he.2.trans ordered.2.2.2.2.le⟩
        rw [Alpha.step_eq hc]
        exact Alpha.atMark.left e (Alpha.domain hc) hl

end PL01.Family.TwoQuery.Slate
