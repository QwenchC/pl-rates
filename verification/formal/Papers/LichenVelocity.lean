import Papers.LichenSplit
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
namespace Profile
variable {r : Profile N}
namespace Good
variable (v : r.Good)
include v

lemma weight (hx : x ∈ Icc (0:ℝ) r.h) :
    r.δ*r.ω ≤ Saddle.price r.M r.δ r.I r.B x := by
  obtain ⟨I,hR,_⟩ := v.start
  have hp := v.dial_pos hx
  have hw := v.segment.axis
  have hk : denom r.M r.I r.B.t ≤ 1 :=
    sub_le_self _ (mul_nonneg hw.wt.le (sq_nonneg _))
  have he : denom r.M r.I r.B.t*r.dial x^2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg (r.dial x)) hk).trans (by simpa using pow_le_pow_left₀ hp.le (v.dial_range hx).2 2)
  refine (le_div_iff₀ (mul_pos hw.dn (sq_pos_of_pos hp))).mpr ?_
  exact (mul_le_of_le_one_right (mul_pos v.dp v.speed).le he).trans
    (mul_le_mul_of_nonneg_left (hR.intensity v.dp) v.dp.le)

lemma high (i : Ix N) (hx : x ∈ Icc (0:ℝ) r.h) :
    theta (r.step x) i ≤ theta r.last i := by
  have ha : 0 ≤ Saddle.coef r.M r.I i := by
    by_cases hi : i ∈ r.I
    · exact (v.segment.dir _ hi).le
    exact (v.segment.axis.reg.absent hi).ge
  have hh : MonotoneOn (fun t => theta (r.step t) i) (Icc (0:ℝ) r.h) := by
    apply rising
    intro t ht
    have hp := (mul_pos v.dp v.speed).le.trans (v.weight ht)
    exact ⟨_,theta_d v.segment.axis (v.dial_pos ht).ne' i,mul_nonneg hp ha⟩
  exact hh hx (right_mem_Icc.mpr v.pos.le) hx.2

lemma velocity_range (i : Ix N) (hx : x ∈ Icc (0:ℝ) r.h) :
    (r.step x).v i ∈ Icc (0:ℝ) (theta r.last i/r.ω) := by
  have hv := (v.prior i).trans_le ((v.path hx).price_up v.dp i)
  have hw : 0 ≤ (r.step x).v i := nonneg_of_mul_nonneg_right hv.le (v.path hx).positive
  refine ⟨hw,(le_div_iff₀' v.speed).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right ((v.path hx).intensity v.dp) hw).trans (v.high i hx)

lemma distance (i : Ix N) (hx : x ∈ Icc (0:ℝ) r.h) :
    r.leg x i ∈ Icc (0:ℝ) (r.h*(theta r.last i/r.ω)) := by
  have he (t) (ht : t ∈ Icc (0:ℝ) r.h) :
      (r.step t).v i*r.dial t ∈ Icc (0:ℝ) (theta r.last i/r.ω) :=
    ⟨mul_nonneg (v.velocity_range i ht).1 (v.dial_pos ht).le,
      (mul_le_of_le_one_right (v.velocity_range i ht).1 (v.dial_range ht).2).trans
        (v.velocity_range i ht).2⟩
  have df (t) : HasDerivAt (fun u => (r.step u).path i) ((r.step t).v i*r.dial t) t :=
    Saddle.path_d v.dp v.segment.axis i t
  have inc : MonotoneOn (fun t => (r.step t).path i) (Icc (0:ℝ) r.h) :=
    rising fun t ht => ⟨_,df t,(he _ ht).1⟩
  have hl := delta_le (a:=theta r.last i/r.ω) (f:=fun t => (r.step t).path i) hx.2
    (fun t ht => ⟨_,df t,(he t ⟨hx.1.trans ht.1,ht.2⟩).2⟩)
  refine ⟨sub_nonneg.mpr (inc hx (right_mem_Icc.mpr v.pos.le) hx.2),hl.trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hx.1)
    (div_nonneg ((v.prior i).trans_le (v.complete.price_up v.dp i)).le v.speed.le)
end Good
end Profile

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
