import Papers.ReturnLift
import Papers.CutoffBounds
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

lemma forward {N R G D H : ℝ} (hn : R≤N) (hg : 3/5≤G) (hh : 0≤H) (hr : 0≤R)
    (he : 5*N*D≤3*H) : R*D≤G*H := by
  rcases le_total 0 D with hd|hd
  · linarith only [mul_le_mul_of_nonneg_right hn hd,he,mul_le_mul_of_nonneg_right hg hh]
  exact (mul_nonpos_of_nonneg_of_nonpos hr hd).trans
    (mul_nonneg ((by norm_num : (0:ℝ)≤3/5).trans hg) hh)

lemma lift_le {L : Frame p ℓ} (D : L.Spot z) (hz : 0<z) (ht : t∈Icc (-z) z)
    {H X : ℝ} (hh : 0≤H) (h1 : 5*Polys.nu (z^2) (t/z) ℓ*X≤3*H) :
    R ℓ t*X≤gamma ℓ z*H := by
  have hi : |t|<1 := (abs_le.mpr ht).trans_lt D.hu
  have e : Polys.nu (z^2) (t/z) ℓ=n ℓ t := by unfold Polys.nu n;field_simp
  rw [e] at h1
  exact forward (R_le L.lt hi) (gs_bound D hz) hh (Rp L.lt hi).le h1

lemma a1 {L : Frame p ℓ} (D : L.Spot z) (hz : 0<z) (hl : 3/4≤ℓ)
    (ht : t∈Icc (-z) z) (hm : m∈Icc (z^2) 1) :
    R ℓ t*Polys.loss (z^2) (t/z) m≤gamma ℓ z*Polys.Hone (z^2) (t/z) ℓ p m := by
  have Z := D.zone hz hl ht
  exact lift_le D hz ht (Z.hpos L.gap.le hm) (Z.test L.gap.le hm)

lemma a0 {L : Frame p ℓ} (D : L.Spot z) (hz : 0<z) (hl : 3/4≤ℓ)
    (ht : t∈Icc (-z) z) :
    R ℓ t*(1-ℓ*z^2)+ℓ*z*(t+z)*(R ℓ t*Polys.loss (z^2) (t/z) 1) ≤
    (R ℓ z+ℓ*z*(t+z)*gamma ℓ z)*Polys.Hone (z^2) (t/z) ℓ p 1 := by
  have Z := D.zone hz hl ht
  have hh := Z.hpos L.gap.le (right_mem_Icc.mpr D.qlt.le)
  have e := lift_le D hz ht hh (Z.strong_test L.gap.le)
  rw [← mul_div_assoc,div_le_iff₀ Z.lpos] at e
  have h1 : ℓ*z^2*(t/z)=ℓ*z*t := by field_simp
  have h2 : ℓ*z^2*(1+t/z)=ℓ*z*(t+z) := by field_simp;ring
  rw [h1,h2] at e
  rw [← gs L.lt D.abs,n]
  linarith only [e]
end Cutoff
end PL01.Family.PG.Transfer
