import Papers.CutoffEnvelope
import Papers.CutoffMean
import Papers.CutoffSeed
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

def bump (z t : ℝ) := (8*z-t)/9

lemma combine {a b u j r s k x d : ℝ} (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (hj : 0<j) (hx : 0≤x) (hk : 0≤k)
    (h0 : a*s*b≤d*r*k) (h1 : d*j≤a*u) (h2 : x*k*u≤y*b*j) :
    s*x≤r*y := by
  apply le_of_mul_le_mul_left _ (show 0<a*b*j by positivity)
  linear_combination (x*j)*h0+(r*k*x)*h1+(a*r)*h2

lemma slot (D : Polys.Zone q y ℓ) (b : ℝ) (hs : Polys.Side y b) :
    0<1-pivot q*y^2 ∧ 0≤1-q*y*((8-y)/9) ∧ 0≤1+q-b/5*q*(1-y) := by
  have hy := D.hy
  have hu : (8-y)/9∈Icc (0:ℝ) 1 := by constructor <;> linarith [hy.1,hy.2]
  have hm := (sq_le_sq.mpr (abs_le.mpr hy |>.trans (le_abs_self 1)))
  rw [one_pow] at hm
  have hp := D.hq
  have ht := D.hu
  have h : pivot q<1 := (pivot_le D).trans_lt (by
    nlinarith only [ht,D.ht,hp])
  have hh : 0≤pivot q := div_nonneg (le_max_of_le_left (by positivity)) (by norm_num)
  refine ⟨sub_pos.mpr ((mul_le_of_le_one_right hh hm).trans_lt h),
    sub_nonneg.mpr ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hy.2) hu.1).trans
      ((mul_le_of_le_one_right hp hu.2).trans ht.le)
  have he : b/5≤1 := by rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have h1 := mul_le_mul_of_nonneg_right he (mul_nonneg hp (sub_nonneg.mpr hy.2))
  nlinarith only [h1,ht,mul_le_mul_of_nonneg_left hy.1 hp]

lemma restore {L : Frame p ℓ} (U : Orbit p ℓ z S F) (D : L.Spot z)
    (hl : 3/4≤ℓ) (hh : 0≤P ℓ S F (-z)) (hr : S (-z)*(1+z^2)≤S z*(1-z^2))
    (ht : t∈Icc (-z) z) :
    S t*(1-t*bump z t)≤S z*(1-z*bump z t) := by
  have Z := D.zone U.hz hl ht
  have H : Orbit.Profile U := ⟨hh,gs_bound D U.hz⟩
  obtain ⟨d,hs⟩ : ∃ d,Polys.Side (t/z) d := by
    rcases le_total (t/z) 0 with h|h
    · exact ⟨5,Or.inl ⟨h,rfl⟩⟩
    exact ⟨3,Or.inr ⟨h,rfl⟩⟩
  have hm := mean Z L.lt U.hz U.ht
  rw [mul_div_cancel₀ _ U.hz.ne'] at hm
  have he := H.envelope ht hs hr
  have hq := Z.return_sign hs
  obtain ⟨h1,h2,h3⟩ := slot Z d hs
  have hv := combine (Rp L.lt (U.inside_arc ht)) (show 0<1+z^2 by positivity)
    (U.strict z (right_mem_Ioc.mpr (neg_lt_self U.hz))).1 h1 h2
    h3 he hm hq
  have h := U.hz
  rw [show z^2*(t/z)*((8-t/z)/9)=t*bump z t by unfold bump;field_simp,
    show z^2*((8-t/z)/9)=z*bump z t by unfold bump;field_simp] at hv
  exact hv
end Cutoff
end PL01.Family.PG.Transfer
