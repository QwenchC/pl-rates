import Papers.ContactLimit
import Papers.ContactCone
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)
open Fan (Motion)
variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)

lemma left_slope (ht : t∈Ioo 0 B.A) : (B.path t).proj≤B.y0+(B.path t).a*x0 L := by
  obtain ⟨i,h⟩ := B.cover ht.1
  have hh := Ico_subset_Icc_self h
  have h0 : i < 0 := B.order.lt_iff_lt.mp (by simpa [step] using h.1.trans_lt ht.2)
  rw [← B.base]
  exact (B.brackets hh).2.trans (B.level_rise (B.step_small hh) (show i+1≤0 by omega))
lemma right_slope (ht : B.A<t) : B.y0+(B.path t).a*x0 L≤(B.path t).proj := by
  obtain ⟨i,h⟩ := B.cover (B.ap.trans ht)
  have hh := Ico_subset_Icc_self h
  have h0 : 0 < i+1 := B.order.lt_iff_lt.mp (by simpa [step] using ht.trans h.2)
  rw [← B.base]
  exact (B.level_rise (B.step_small hh) (show 0 ≤ i by omega)).trans (B.brackets hh).1

def motion : Motion ℓ p √(1-ℓ) k where
  curve := ⟨B.run.hl,B.run.lt,sqrt_pos.mpr (sub_pos.mpr B.run.lt),
    sq_sqrt (sub_nonneg.mpr B.run.lt.le)⟩
  low := B.run.gap
  hp := B.run.hp
  hi := B.run.hu
  hk := hk
  eqn := he
  angle t := (B.path t).a
  rad t := (B.path t).r ℓ
  W t := (B.path t).w
  R t := (B.path t).Z
  T t := (B.path t).U ℓ
  small t := ⟨B.path_small t,vp B.run.lt (B.path_small t),vs B.run.lt (B.path_small t)⟩
  height t := by
    have h := (B.path t).height B.run.gap B.run.lt (B.path_small t)
    rw [B.path_time] at h
    exact h
  rc := B.global_cont hk he .horiz
  tc := B.global_cont hk he .vert
  wc := B.global_cont hk he .mass
  dr t h := B.global_deriv hk he .horiz h
  dt t h := B.global_deriv hk he .vert h
  dw t h := B.global_deriv hk he .mass h

lemma mx (t : ℝ) : (B.motion hk he).X t=(B.path t).x := by
  change (B.path t).a*(B.path t).w-(B.path t).Z=_
  simp [Node.Z]
lemma my (t : ℝ) : (B.motion hk he).U t=(B.path t).y/k := by
  change ((B.path t).U ℓ+Fan.theta (B.path t).a ((B.path t).r ℓ)*(B.path t).w)/k=_
  simp [Node.U]

lemma at_proj (t : ℝ) :
    k*(B.motion hk he).U t-(B.motion hk he).angle t*(B.motion hk he).X t=(B.path t).proj := by
  rw [B.mx,B.my,mul_div_cancel₀ _ hk.ne']
  rfl
end Seed
end PL01.Family.PG.Transfer
