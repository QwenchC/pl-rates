import Papers.MyrtleTests
import Papers.MyrtleShift
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {M : Way} {c a t s : ℝ} {b : Bool}
namespace Way

structure Admissible (Y : Alpha.Data) (R : LocalParam) (s : ℝ) : Prop where
  valid : R.Legal Y
  range : s≤1/Y.z
  strict : (R.sample Y).t≤(R.sample Y).τ
  turn : 0<(R.sample Y).turn s

lemma extract {R : LocalParam} {q : Prop} (h : top Y R (regularTest Y R s q)) :
    Admissible Y R s ∧ q := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hq⟩
  exact ⟨⟨⟨h₀,h₁,h₂,h₃,h₄,sub_pos.mp h₅,sub_pos.mp h₆,h₇⟩,
    (sub_pos.mp h₈).le,(sub_pos.mp h₉).le,h₁₀⟩,hq⟩

lemma order (H : Y.Good) (ht : t∈Icc (0:ℝ) 1) :
    ((early c).step Y t).u≤((early c).step Y t).v := by
  have hn := mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left H.l H.b.le))
    (sub_nonneg.mpr ht.2)
  exact le_add_of_nonneg_right hn

lemma charge_ready {R : LocalParam} (H : Y.Good)
    (ha : Admissible Y R s) (ho : R.u≤R.v) (hm : (R.sample Y).Funded s)
    (hf : feeTest (R.sample Y) s) (hs : 0≤ s) :
    (R.sample Y).Safe s := by
  refine ⟨ha.valid.proper H,ha.strict,ha.valid.order ho,ha.range,ha.turn,hm,
    fun h => False.elim ((not_lt.mpr hs) h),?_,hf.2⟩
  exact hf.1.imp_right le_of_lt

lemma early_sign (H : Y.Good) (ha : 0≤a) (ht : t∈Icc (0:ℝ) 1) :
    0≤(early c).lift Y a t := by
  change 0≤a*(Y.x*t)*(1+3/5*(1-t))
  have hn := sub_nonneg.mpr ht.2
  have hp := H.x0
  have hh := ht.1
  positivity

def feasible (Y : Alpha.Data) (M : Way) (a : ℝ) :=
  ∀ t∈Icc (0:ℝ) 1,(M.step Y t).Legal Y ∧ (M.row Y t).Safe (M.lift Y a t)
end Way

end PL01.Family.TwoQuery.Slate.Motion
