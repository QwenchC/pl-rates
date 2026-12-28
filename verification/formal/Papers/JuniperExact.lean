import Papers.JuniperFull
import Papers.OasisAll
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}

open Module
universe u
variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {H : ℝ}
theorem Chart.Working.exact {X : Chart} (h : X.Working) (hc : X.Full)
    (ha : X.a=p/(1-p)) (hp : 0<p) (hu : p<1) (hH : 0<H) :
    Pattern.Exact E p H X.Q :=
  h.1.stationary.exact_value hc ha hp hu hH

theorem Delta.exact (hp : p∈Ioc (0:ℝ) (ratio Delta.mark)) (hH : 0<H) :
    Pattern.Exact E p H (chosen p).Q := by
  have he := Delta.atMark.inside.2
  have hm := ordered.1
  have hu := hp.2.trans_lt (ratio_lt Delta.mark)
  have hh : p≤1/2 := hp.2.trans ((ratio_mono hm.le (by linarith : Delta.mark<1)).le.trans
    (by norm_num [ratio]))
  have hx := coordinate_pos hp.1 hu
  have hv : coordinate p≤Delta.mark := by
    by_contra! ht
    have hr := ratio_mono hm.le ht
    rw [inverse hp.1.le hu] at hr
    exact not_lt.mpr hp.2 hr
  have hf : (chosen p).Full := by
    rw [chosen,ite_eq_left hh,lowChart,firstHalf,ite_eq_left hv]
    exact Delta.full ⟨hx,hv⟩
  obtain ⟨ht,ha⟩ := solution_all hp.1 hu
  exact ht.exact E hf ha hp.1 hu hH

end PL01.Family.TwoQuery.Slate
