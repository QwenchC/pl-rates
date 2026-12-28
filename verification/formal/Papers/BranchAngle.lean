import Papers.BranchMap
/-! A bounded, strictly increasing coordinate for Y. Its value is Y² / (1+Y²). -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

def squash (y : ℝ) := y/(1+y)

lemma squash_lt {v : ℝ} (hy : 0≤y) (h : y<v) : squash y<squash v := by
  have hv := hy.trans h.le
  rw [squash,squash,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

namespace Frame
variable (L : Frame p ℓ)
def rMark (p ℓ z : ℝ) := squash (yR p ℓ z)
def sMark (z : ℝ) := L.o z^2*(1-p)/(L.o z^2*(1-p)+z^2*(p-ℓ))
def mark (t : ℝ) := L.stitch t (rMark p ℓ) L.sMark

include L in
lemma yr_nn (t : ℝ) : 0≤yR p ℓ t :=
  div_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr L.hu.le)) (sub_nonneg.mpr L.gap.le)

lemma ys_pos (hz : 0<z) : 0<L.yS z :=
  div_pos (mul_pos (sq_pos_of_pos (Spot.o_pos L _)) (sub_pos.mpr L.hu))
    (mul_pos (sq_pos_of_pos hz) (sub_pos.mpr L.gap))

lemma s_chart (hz : 0<z) : L.sMark z=squash (L.yS z) := by
  have hv := Spot.o_pos L z
  have hp := sub_pos.mpr L.hu
  have hg := sub_pos.mpr L.gap
  unfold sMark squash yS
  field_simp
  ring

lemma s_start : L.sMark 0=1 := by
  have hv := Spot.o_pos L 0
  have hp := sub_pos.mpr L.hu
  unfold sMark
  simp [div_self (show L.o 0^2*(1-p)≠0 by positivity)]

include L in
lemma r_rise : StrictMonoOn (rMark p ℓ) (Ici 0) := by
  intro x hx y _ h
  exact squash_lt (L.yr_nn x) (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (sq_lt_sq' (by linarith [show 0≤x from hx]) h) (sub_pos.mpr L.hu)) (sub_pos.mpr L.gap))

variable {L}
namespace Join
variable (j : L.Join t)
include j

lemma m_eq : rMark p ℓ t=L.sMark t := by rw [rMark,j.y_eq,L.s_chart j.hz]

lemma s_fall : StrictAntiOn L.sMark (Icc (0:ℝ) t) := by
  intro x hx y hy h
  have hh := hx.1.trans_lt h
  rw [L.s_chart hh]
  rcases hx.1.eq_or_lt with hx'|hx'
  · subst x
    rw [L.s_start,squash,div_lt_one (by linarith [L.ys_pos hh])]
    linarith
  rw [L.s_chart hx']
  apply squash_lt (L.ys_pos hh).le
  have hs := j.ratio_falls ⟨hx',hx.2⟩ ⟨hh,hy.2⟩ h
  have hc : 0<L.o y/y := div_pos (Spot.o_pos L _) hh
  have he : (L.o y/y)^2<(L.o x/x)^2 := by
    change L.o y/y<L.o x/x at hs
    nlinarith
  have h1 := mul_lt_mul_of_pos_right he (div_pos (sub_pos.mpr L.hu) (sub_pos.mpr L.gap))
  simpa only [div_pow,div_mul_div_comm,yS] using h1

lemma cM : ContinuousOn (L.mark t) (Icc (L.rβ 0) (cut ℓ)) := by
  have hp := sub_pos.mpr L.hu
  have hg := sub_pos.mpr L.gap
  apply j.continuous j.m_eq
  · intro z _
    have hn := L.yr_nn z
    unfold rMark squash
    apply ContinuousWithinAt.div
    · unfold yR;fun_prop (disch:=positivity)
    · unfold yR;fun_prop (disch:=positivity)
    positivity
  intro z hz
  have ho := (j.spot hz).o_cont
  have hv := Spot.o_pos L z
  unfold sMark
  fun_prop (disch:=positivity)
end Join
end Frame
end PL01.Family.PG.Transfer
