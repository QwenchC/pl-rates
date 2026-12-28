import Papers.QuadraticRoot
/-! Two parametrizations up to their common join. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

structure Spot (L : Frame p ℓ) (z : ℝ) : Prop where
  hz : 0≤z
  hu : z<1
  hd : 0≤L.delta z

def lin (z : ℝ) := 2*(1-ℓ)*L.diag z-1-ℓ
def rad (z : ℝ) := rootPos ((1-ℓ)*L.J z) (L.lin z) (L.delta z)
def line (z : ℝ) := (1-ℓ)*w z*L.G z
def o (z : ℝ) := rootPos 1 (L.line z) 1

variable {L}
lemma Join.spot (j : L.Join t) (h : z∈Icc (0:ℝ) t) : L.Spot z := by
  have hu := h.2.trans_lt j.hu
  refine ⟨h.1,hu,?_⟩
  rw [L.delta_eq]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr
    ((L.ratio_strict.monotoneOn ⟨h.1,hu⟩ ⟨j.hz.le,j.hu⟩ h.2).trans_eq j.one))

lemma Join.open_pos (j : L.Join t) (h : z∈Ico (0:ℝ) t) : 0<L.delta z := by
  have hu := h.2.trans j.hu
  rw [L.delta_eq]
  exact mul_pos (by positivity) (sub_pos.mpr
    ((L.ratio_strict ⟨h.1,hu⟩ ⟨j.hz.le,j.hu⟩ h.2).trans_eq j.one))

lemma join_zero (L : Frame p ℓ) : L.Spot 0 := ⟨le_rfl,zero_lt_one,by simp [delta]⟩

namespace Spot
variable (D : L.Spot z)
include D

lemma mem : z∈Ico (0:ℝ) 1 := ⟨D.hz,D.hu⟩
lemma abs : |z|<1 := (abs_of_nonneg D.hz).trans_lt D.hu
lemma qlt : z^2<1 := by nlinarith [D.hz,D.hu]
lemma hA : 1≤L.diag z := (L.signs' D.mem).1
lemma hG : 0<L.G z := (L.signs' D.mem).2.1
lemma hJ : 0<L.J z := (L.signs' D.mem).2.2
lemma mass : (1-ℓ)*z^2*L.G z≤1+z^2 := sub_nonneg.mp D.hd
lemma lower_A : 1+ℓ*z^2*L.G z≤L.diag z := by
  rcases D.hz.eq_or_lt with h|h
  · subst z; simp [L.unit.1]
  have he := (L.top_order h D.hu).2.2.1
  rw [L.top_eq] at he
  linarith only [he]

lemma linear_pos (h : L.delta z=0) : 0<L.lin z := by
  have hd := sub_pos.mpr L.lt
  unfold lin
  rcases le_total ℓ 0 with he|he
  · linarith only [he,mul_le_mul_of_nonneg_left D.hA hd.le]
  rw [delta] at h
  linarith only [hd,mul_le_mul_of_nonneg_left D.lower_A hd.le,
    congrArg (fun v => ℓ*v) h,mul_nonneg he (sq_nonneg z)]

lemma radial_root : Root ((1-ℓ)*L.J z) (L.lin z) (L.delta z) :=
  ⟨mul_pos (sub_pos.mpr L.lt) D.hJ,D.hd,D.linear_pos⟩
lemma rad_nn : 0≤L.rad z := D.radial_root.nn
lemma radial :
    (1-ℓ)*L.J z*L.rad z^2+L.lin z*L.rad z=L.delta z := D.radial_root.equation
lemma normal : 0<2*((1-ℓ)*L.J z)*L.rad z+L.lin z := D.radial_root.slope
lemma rad_eq (h : L.delta z=0) : L.rad z=0 := D.radial_root.at_zero h

omit D in
lemma straight_root (L : Frame p ℓ) (z : ℝ) : Root 1 (L.line z) 1 :=
  ⟨zero_lt_one,zero_le_one,by norm_num⟩

lemma line_pos : 0<L.line z :=
  mul_pos (mul_pos (sub_pos.mpr L.lt) (wpos D.abs)) D.hG
omit D in
lemma o_pos (L : Frame p ℓ) (z : ℝ) : 0<L.o z := (straight_root L z).pos zero_lt_one
omit D in
lemma straight (L : Frame p ℓ) (z : ℝ) : L.o z^2+L.line z*L.o z=1 := by
  simpa only [one_mul,o] using (straight_root L z).equation

lemma o_lt : L.o z<1 := by nlinarith [straight L z,mul_pos D.line_pos (o_pos L z)]

omit D in
lemma o_identity (L : Frame p ℓ) (z : ℝ) :
    (L.o z-z^2)*(L.o z+z^2+L.line z)=w z*L.delta z := by
  have h := straight L z
  unfold line at h
  unfold w at h
  unfold delta line w
  linarith only [h]

lemma o_ge : z^2≤L.o z := by
  have h := D.line_pos
  have hi := o_pos L z
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ((o_identity L z).symm ▸
    mul_nonneg (wpos D.abs).le D.hd) (by positivity))

lemma o_eq (h : L.delta z=0) : L.o z=z^2 := by
  have hv := D.line_pos
  have hi := o_pos L z
  have e := o_identity L z
  rw [h,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
end Spot
end Frame
end PL01.Family.PG.Transfer
