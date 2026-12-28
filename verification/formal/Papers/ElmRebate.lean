import Papers.ElmBuild
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}

def refund (W R : ℝ) := 5/3*(W-R)-(W^3-R^3)/(2*W^2)
lemma upper_cap (h : r∈Icc (0:ℝ) W) :
    cap W r≤5/3-3/2*(r/W)^2 := by
  nlinarith [cap_sq h,sq_nonneg (cap W r-1/3)]

lemma refund_int (hW : 0<W) (hr : R∈Icc (0:ℝ) W) :
    (∫ v in R..W,cap W v)≤refund W R := by
  let F := fun u : ℝ => 5/3*u-u^3/(2*W^2)
  let g := fun u : ℝ => 5/3-3/2*(u/W)^2
  have hg : Continuous g := by unfold g;fun_prop
  have hd (x : ℝ) : HasDerivAt F (g x) x := by
    unfold F g
    convert (((hasDerivAt_id' x).const_mul (5/3:ℝ)).sub
      (((hasDerivAt_id' x).pow 3).div_const (2*W^2))) using 1 <;> try rfl
    norm_num
    field_simp
  refine (intervalIntegral.integral_mono_on hr.2 ((cap_cont W).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) ?_).trans_eq ?_
  · exact fun _ hx => upper_cap ⟨hr.1.trans hx.1,hx.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hg.intervalIntegrable _ _)]
  unfold F refund
  ring

lemma truncated_identity (hW : 0<W) (hz : 0<z) (hk : 0≤k) (ht : k≤1/z)
    (hr : Pattern.reach W k=R) :
    z*sag W (1/z) k=z*sag W (1/z) 0+(R^2-W^2)/2+
      z*(∫ v in R..W,cap W v) := by
  have h₀ : Sector W (1/z) 0 := ⟨hW,le_rfl,by positivity⟩
  have h₁ : Sector W (1/z) k := ⟨hW,hk,ht⟩
  have e : Pattern.reach W 0=W := by simp [Pattern.reach]
  rw [sag_eq,sag_eq,m₁,m₁,← h₁.area_eq,← h₀.area_eq,hr,e,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((cap_cont W).intervalIntegrable (Pattern.reach W (1/z)) R)
      ((cap_cont W).intervalIntegrable R W)]
  field_simp
  ring
lemma refund_bound (hW : 0<W) (hz : 0<z) (hk : 0≤k) (ht : k≤1/z)
    (hr : Pattern.reach W k=R) :
    z*sag W (1/z) k≤z*sag W (1/z) 0+(R^2-W^2)/2+z*refund W R := by
  rw [truncated_identity hW hz hk ht hr]
  have h : R∈Icc (0:ℝ) W := by rw [← hr];exact ⟨(reach_pos hW k).le,reach_le hW k⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left (refund_int hW h) hz.le) _

end PL01.Family.TwoQuery.Slate
