import Family.RRow
/-! Two perturbed oracle evaluations and perturbed linear combinations. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


/-- Relative error on the negative gradient. Each vector can be adversarial. -/
def Read (F : Smooth E) (η : ℝ) (x u : E) :=
  ‖u-negGrad F x‖ ≤ η*‖negGrad F x‖

/-- Total errors at the query point and at the output. Bounds include
errors in real coefficients and in the arithmetic of taking the linear combinations. -/
def Perturbed (F : Smooth E) (η : ℝ) (v : Row) (u z : E) :=
  ∃ y w : E, ‖y-v.α • u‖ ≤ η*‖u‖ ∧ Read F η y w ∧
    ‖z-(v.c • u+v.b • w)‖ ≤ η*(‖u‖+‖w‖)

variable {F : Smooth E} {D δ η : ℝ} {v : Row} {x y u w z : E}

lemma Read.size (h : Read F η x u) (ht : η ≤ 1/1000) :
    ‖u‖ ≤ 1.001*‖negGrad F x‖ := by
  have hj := norm_sub_le_norm_sub_add_norm_sub u (negGrad F x) 0
  rw [sub_zero,sub_zero] at hj
  unfold Read at h
  linarith only [hj,h,mul_le_mul_of_nonneg_right ht (norm_nonneg (negGrad F x))]

lemma Read.size_rev (h : Read F η x u) (ht : η ≤ 1/1000) :
    0.999*‖negGrad F x‖ ≤ ‖u‖ := by
  have hj := norm_sub_le_norm_sub_add_norm_sub (negGrad F x) u 0
  rw [sub_zero,sub_zero,norm_sub_rev (negGrad F x)] at hj
  unfold Read at h
  linarith only [hj,h,mul_le_mul_of_nonneg_right ht (norm_nonneg (negGrad F x))]

lemma Read.at_probe (h : Read F η 0 u) (he : 0 ≤ η) (ht : η ≤ 1/1000)
    (r : Valid v) (hy : ‖y-v.α • u‖ ≤ η*‖u‖) :
    ‖y-v.point F‖ ≤ 4*η*‖negGrad F 0‖ := by
  have hj := norm_sub_le_norm_sub_add_norm_sub y (v.α • u) (v.point F)
  rw [Row.point,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by linarith only [r.α.1] : 0 ≤ v.α)] at hj
  have hk := mul_le_mul_of_nonneg_left (h.size ht) he
  have hw := mul_le_mul_of_nonneg_right r.α.2 (norm_nonneg (u-negGrad F 0))
  unfold Read at h
  unfold Row.point
  linarith only [hj,hy,hw,h,hk,mul_nonneg he (norm_nonneg (negGrad F 0))]

lemma Read.second (h : Read F η 0 u) (he : 0 ≤ η) (ht : η ≤ 1/1000)
    (r : Valid v) (hy : ‖y-v.α • u‖ ≤ η*‖u‖) (hw : Read F η y w)
    (m : Model D F) (hd : 0 < D) :
    ‖w-negGrad F (v.point F)‖ ≤ 6*η*‖negGrad F 0‖ ∧
    ‖w‖ ≤ 1.9*‖negGrad F 0‖ := by
  have hs := (ng_lip F y _).trans (h.at_probe he ht r hy)
  have hj := norm_sub_le_norm_sub_add_norm_sub (negGrad F y) (negGrad F (v.point F)) 0
  rw [sub_zero,sub_zero] at hj
  have hk : ‖negGrad F y‖ ≤ 1.51*‖negGrad F 0‖ := by
    linarith only [hj,hs,r.boundB m hd,mul_le_mul_of_nonneg_right ht
      (norm_nonneg (negGrad F 0)),norm_nonneg (negGrad F 0)]
  have hl := hw.size ht
  unfold Read at hw
  exact ⟨by linarith only [norm_sub_le_norm_sub_add_norm_sub w (negGrad F y) (negGrad F (v.point F)),
    hw,hs,mul_le_mul_of_nonneg_left hk he,mul_nonneg he (norm_nonneg (negGrad F 0))],
    by linarith only [hk,hl,norm_nonneg (negGrad F 0)]⟩

lemma Perturbed.close (hz : Perturbed F η v u z) (h : Read F η 0 u)
    (he : 0 ≤ η) (ht : η ≤ 1/1000) (r : Valid v) (m : Model D F) (hd : 0 < D) :
    ‖z-v.out F‖ ≤ 22*η*‖negGrad F 0‖ := by
  obtain ⟨y,w,hy,hw,hz⟩ := hz
  obtain ⟨h₁,h₂⟩ := h.second he ht r hy hw m hd
  have hj := norm_sub_le_norm_sub_add_norm_sub z (v.c • u+v.b • w) (v.out F)
  have hh : v.c • u+v.b • w-v.out F =
      v.c • (u-negGrad F 0)+v.b • (w-negGrad F (v.point F)) := by
    rw [Row.out,smul_sub,smul_sub];abel
  rw [hh] at hj
  have hp := norm_add_le (v.c • (u-negGrad F 0)) (v.b • (w-negGrad F (v.point F)))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by
       linarith only [r.c.1] : 0 ≤ v.c),abs_of_nonneg (by linarith only [r.b.1] : 0 ≤ v.b)] at hp
  have hk := mul_le_mul_of_nonneg_left (add_le_add (h.size ht) h₂) he
  unfold Read at h
  linarith only [hj,hp,hz,hk,h,h₁,mul_le_mul_of_nonneg_right r.c.2 (norm_nonneg (u-negGrad F 0)),
    mul_le_mul_of_nonneg_right r.b.2 (norm_nonneg (w-negGrad F (v.point F))),
    mul_nonneg he (norm_nonneg (negGrad F 0))]


lemma Perturbed.loss (hz : Perturbed F η v u z) (h : Read F η 0 u)
    (he : 0 ≤ η) (ht : η ≤ 1/1000) (r : Valid v) (m : Model D F) (hd : 0 < D) :
    F.f z ≤ F.f (v.out F)+100*η*‖negGrad F 0‖^2 := by
  have hn := hz.close h he ht r m hd
  have hq := (le_abs_self _).trans (F.quadratic (v.out F) (z-v.out F))
  rw [add_sub_cancel] at hq
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm (F.g (v.out F)) (z-v.out F))
  have hc := r.boundC m hd
  rw [negGrad,norm_neg] at hc
  have hs : ‖z-v.out F‖ ≤ 0.022*‖negGrad F 0‖ := by
    linarith only [hn,mul_le_mul_of_nonneg_right ht (norm_nonneg (negGrad F 0))]
  have hp := mul_le_mul hc hn (norm_nonneg _) (by positivity)
  have hh := mul_le_mul hs hn (norm_nonneg _) (by positivity)
  linarith only [hq,hu,hp,hh,mul_nonneg he (sq_nonneg ‖negGrad F 0‖)]

/-- Independently rounded real coefficients are included when the remaining
linear combinations use exact arithmetic. -/
lemma Perturbed.rounded (v' : Row) (hα : |v'.α-v.α| ≤ η)
    (hc : |v'.c-v.c| ≤ η) (hb : |v'.b-v.b| ≤ η)
    (hw : Read F η (v'.α • u) w) :
    Perturbed F η v u (v'.c • u+v'.b • w) := by
  refine ⟨v'.α • u,w,?_,hw,?_⟩
  · rw [←sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hα (norm_nonneg _)
  rw [show v'.c • u+v'.b • w-(v.c • u+v.b • w) =
      (v'.c-v.c) • u+(v'.b-v.b) • w by rw [sub_smul,sub_smul];abel,mul_add]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
                   (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
