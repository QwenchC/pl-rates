import Papers.TansyMiddle
import Papers.TansyStart
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

lemma Gamma.step_negative (he : e∈Icc Delta.mark mark) : (shape e).separation<0 := by
  have h := domain he
  have H := (regular h).good (by linarith [h.1]) (JoinThree.crosses.after h he.1)
  have hm : (atE path e).sep<0 := (regular h).sep_neg
  rw [Data.sep,Data.term285,mul_zero,zero_div,mul_zero,add_zero] at hm
  exact H.short_gap.trans_lt hm

lemma Beta.step_negative (he : e∈Icc Gamma.mark mark) : (shape e).separation<0 := by
  have h := domain he
  have H := (regular h).good (by linarith [h.1])
  exact H.separation.trans_lt (show (atE path e).sep<0 from (regular h).sep_neg)

lemma Alpha.step_eq (he : e∈Icc Beta.mark 1) : (shape e).separation=readsep e := by
  have h := domain he
  exact ((regular h).good (by linarith [h.1]) (JoinOne.crosses.after h he.1)).separation

end PL01.Family.TwoQuery.Slate
