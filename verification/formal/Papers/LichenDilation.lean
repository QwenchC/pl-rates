import Papers.LichenProfile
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

omit v in
lemma time_d (x : ℝ) :
    HasDerivAt (fun y => (r.step y).t) (r.δ*r.dial x) x :=
  Saddle.time_d r.M r.δ r.I r.B x

lemma derivative (hx : x ∈ Icc (0:ℝ) r.h) :
    ∃ z, HasDerivAt r.dial z x ∧ z ≤ 0 := by
  have he : HasDerivAt r.dial (-(r.δ*r.axis^2*(r.step x).t)) x := by
    change HasDerivAt (rot r.δ r.axis 1 r.spin) _
      x
    convert rot_d r.δ r.axis 1 r.spin x using 1
    change -(r.δ*r.axis^2*rot r.δ r.axis r.B.t 1 x) =
      r.δ*rot r.δ r.axis r.spin (-(r.axis^2)*1) x
    simp only [rot,spin,bend,axis]
    ring
  exact ⟨_,he,neg_nonpos.mpr (mul_nonneg
    (mul_nonneg v.dp.le (sq_nonneg _)) (v.step_time hx).le)⟩

lemma dial_range (hx : x ∈ Icc (0:ℝ) r.h) : r.dial x ∈ Icc 0.95 1 := by
  have ha := delta_le (f:=r.dial) (a:=0) hx.2
    (fun _ ht => v.derivative (Icc_subset_Icc_left hx.1 ht))
  have hb := delta_le (f:=r.dial) (a:=0) hx.1
    (fun _ ht => v.derivative (Icc_subset_Icc_right hx.2 ht))
  have hz : r.dial 0=1 := dilation_zero _ _ _ _
  constructor <;> linarith only [ha,hb,hz,v.endRate]

lemma dial_pos (hx : x ∈ Icc (0:ℝ) r.h) : 0 < r.dial x := v.segment.scale _ hx

lemma length (hx : x ∈ Icc (0:ℝ) r.h) : r.last.len-(r.step x).len ≤ r.h := by
  have h := delta_le (f:=fun t => (r.step t).len) (a:=1) hx.2 (by
    intro t ht
    exact ⟨_,Saddle.length_d _ _ _ _ _,(v.dial_range ⟨hx.1.trans ht.1,ht.2⟩).2⟩)
  change (r.step r.h).len-_ ≤ _
  linarith only [h,hx.1]

lemma Z_d (x : ℝ) : HasDerivAt r.Z ((r.dial x)^2) x := by
  rw [sq]
  exact moment_d v.dp v.fp 1 (r.δ*r.spin) 1 r.spin x
lemma W_d (x : ℝ) : HasDerivAt r.W ((r.step x).t*r.dial x) x :=
  moment_d v.dp v.fp r.B.t (r.δ*1) 1 r.spin x

def pair (v : r.Good) : Pair r.δ r.h where
  Z := r.Z
  W := r.W
  z u := (r.dial u)^2
  w u := (r.step u).t*r.dial u
  dz := v.Z_d
  dw := v.W_d
  size _ hu := ⟨sq_nonneg _,(pow_le_pow_left₀ (v.dial_pos hu).le
    (v.dial_range hu).2 2).trans_eq (one_pow _)⟩
  slope _ hu _ hv he := ratio_slope (f:=fun x => (r.step x).t) (g:=r.dial) v.dp hu hv he
    (fun _ => v.dial_range) (fun _ h => (v.step_time h).le)
    (fun x _ => time_d x) (fun _ => v.derivative)
end Good
end Profile

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
