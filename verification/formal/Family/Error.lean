import Family.Drift
/-! The cutoff only costs a small relative gradient perturbation and small Lipschitz errors. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

def charge (K δ : ℝ) := 10000*K^4*δ

namespace Uniform
variable (H : Uniform A F p K)
include H

lemma relative (hd : 0 ≤ δ) (x : E) :
    ‖A.gr F δ x - A.field F (slow δ x) x‖ ≤ charge K δ * ‖A.field F (slow δ x) x‖ := by
  have hR := rad_big x x
  have hr := rad_pos x x
  have hx : ‖x‖ ≤ rad x x := by unfold rad;linarith [norm_nonneg x]
  have h1 := H.change_pl (slow_mem hd x) hR hx
  have h2 := small_slope (x:=x) (y:=x) hd (by simp)
  have hp := H.pos
  rw [Motion.gr,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  rw [show 3*K^4*rad x x*‖A.field F (slow δ x) x‖*(32*δ/rad x x)=
      96*K^4*δ*‖A.field F (slow δ x) x‖ by field_simp;ring,charge]
  gcongr
  norm_num

lemma drift (hd : δ ∈ unitTime) (h : ‖x-y‖ ≤ 1) :
    ‖A.gr F δ x - A.gr F δ y -
        (A.field F (slow δ x) x - A.field F (slow δ x) y)‖ ≤ charge K δ * ‖x-y‖ := by
  have hR := rad_big x y
  have hr := rad_pos x y
  have hx : ‖x‖ ≤ rad x y := by unfold rad;linarith [norm_nonneg y]
  have hy : ‖y‖ ≤ rad x y := by unfold rad;linarith [norm_nonneg x]
  have hn := hd.1
  have hp := H.pos
  have ht := slow_mem hn x
  have hs := slow_mem hn y
  have h1 := H.field_move ht hs hR hy
  have h2 := H.change_bound ht hR hx
  have h3 := H.change_move ht hs hR hx hy
  have h4 := small_slope (x:=y) (y:=x) hn (by rwa [norm_sub_rev])
  rw [rad_flip] at h4
  have h5 := slope_lip hd h
  have h6 := slow_lip hn h
  have he : span (rad x y) x y (slow δ x) (slow δ y) ≤ 17*‖x-y‖ := by
    unfold span
    have hh := (le_div_iff₀ hr).mp h6
    linarith only [hh,mul_le_mul_of_nonneg_right hd.2 (norm_nonneg (x-y))]
  have hf := h1.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  have hg := h3.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hh := (smul_move _ _ _ _).trans
    (add_le_add (mul_le_mul h2 h5 (norm_nonneg _) (by positivity))
      (mul_le_mul hg h4 (norm_nonneg _) (by positivity)))
  rw [Motion.gr,Motion.gr,show ∀ a b c d e : E,
      (a+b)-(c+d)-(a-e)= (e-c)+(b-d) from fun a b c d e => by abel]
  refine (norm_add_le _ _).trans ((add_le_add hf hh).trans ?_)
  unfold charge
  have hK := mul_le_mul_of_nonneg_right H.big (show 0 ≤ K^3*δ*‖x-y‖ by positivity)
  rw [show 5*K^3*rad x y*(16*δ*‖x-y‖/rad x y)=80*K^3*δ*‖x-y‖ by field_simp;ring,
      show 6*K^4*rad x y^2*(544*δ*‖x-y‖/rad x y^2)=3264*K^4*δ*‖x-y‖ by field_simp;ring,
      show 12*K^4*rad x y*(17*‖x-y‖)*(32*δ/rad x y)=6528*K^4*δ*‖x-y‖ by field_simp;ring]
  linarith only [hK,show 0 ≤ K^4*δ*‖x-y‖ by positivity]

end Uniform

structure Local (p ℓ a : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  nn : ∀ x, 0 ≤ f x
  pl : ∀ x, 2*p*f x ≤ a*‖g x‖^2
  grad : ∀ x, HasGradientAt f (g x) x
  lip : ∀ x y, ‖x-y‖ ≤ 1 → a*‖g x-g y‖ ≤ ‖x-y‖
  mono : ∀ x y, ‖x-y‖ ≤ 1 → ℓ*‖x-y‖^2 ≤ a*⟪g x-g y,x-y⟫

structure Margin (p ℓ p' a b : ℝ) : Prop where
  pa : 0 < a
  cutoff : b ≤ 1
  smooth : a*(1+b) ≤ 1
  lower : ℓ ≤ a*(ℓ-b)
  pl : p ≤ a*(1-b)^2*p'

variable {p' a b : ℝ}

theorem Uniform.local_model (H : Uniform A F p' K) (hl : Strong F ℓ) (hl' : ℓ ≤ 0)
    (hd : δ ∈ unitTime) (h : Margin p ℓ p' a (charge K δ)) :
    Local p ℓ a (A.fn F δ) (A.gr F δ) := by
  have ha := h.pa
  have hnn (x : E) : 0 ≤ A.fn F δ x := mul_nonneg (A.pos _).le (H.nn _)
  refine ⟨hnn,?_,A.gradient F δ,?_,?_⟩
  · intro x
    have h1 := H.relative hd.1 x
    have h2 : (1-charge K δ)*‖A.field F (slow δ x) x‖ ≤ ‖A.gr F δ x‖ := by
      linarith only [h1,norm_le_norm_sub_add (A.field F (slow δ x) x) (A.gr F δ x),
        norm_sub_rev (A.field F (slow δ x) x) (A.gr F δ x)]
    have h3 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h.cutoff) (norm_nonneg _)) h2 2
    rw [mul_pow,A.field_sq] at h3
    have h4 := mul_le_mul_of_nonneg_left (H.pl (A.W (slow δ x) x)) (A.pos (slow δ x)).le
    have h5 := mul_le_mul_of_nonneg_right h.pl (hnn x)
    unfold Motion.fn Motion.value at h5 ⊢
    linarith only [h5,mul_le_mul_of_nonneg_left h3 ha.le,
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ a*(1-charge K δ)^2 by positivity)]
  · intro x y hxy
    have hu := H.drift hd hxy
    have hv := norm_le_norm_sub_add (A.gr F δ x - A.gr F δ y)
      (A.field F (slow δ x) x-A.field F (slow δ x) y)
    have hw := A.field_lip F (slow δ x) x y
    linarith only [mul_le_mul_of_nonneg_left hv ha.le,mul_le_mul_of_nonneg_left hu ha.le,
      mul_le_mul_of_nonneg_left hw ha.le,mul_le_mul_of_nonneg_right h.smooth (norm_nonneg (x-y))]
  intro x y hxy
  have hu := H.drift hd hxy
  have hv := neg_le_abs ⟪A.gr F δ x-A.gr F δ y-
    (A.field F (slow δ x) x-A.field F (slow δ x) y),x-y⟫
  have hw := hv.trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu
    (norm_nonneg _)))
  rw [inner_sub_left] at hw
  have hb := A.mono F hl hl' (slow δ x) x y
  linarith only [mul_le_mul_of_nonneg_left hw ha.le,mul_le_mul_of_nonneg_left hb ha.le,
    mul_le_mul_of_nonneg_right h.lower (sq_nonneg ‖x-y‖)]

theorem small_charge (K : ℝ) (hl : ℓ < 0) (ha : a ∈ Ioo (0:ℝ) 1) (hp : p < a*p') :
    ∃ δ ∈ Ioc (0:ℝ) 1, Margin p ℓ p' a (charge K δ) := by
  have hh : a*ℓ > ℓ := by nlinarith only [hl,ha.2]
  have hc : Tendsto (charge K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [charge,mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        (show ContinuousAt (charge K) 0 by unfold charge;fun_prop).tendsto)
  have h1 := hc.eventually (gt_mem_nhds zero_lt_one)
  have h2 := ((tendsto_const_nhds (x:=a)).mul (tendsto_const_nhds.add hc)).eventually
    (gt_mem_nhds (by simpa using ha.2 : a*(1+0)<1))
  have h3 := ((tendsto_const_nhds (x:=a)).mul (tendsto_const_nhds.sub hc)).eventually
    (lt_mem_nhds (by simpa using hh : ℓ<a*(ℓ-0)))
  have h4 := (((tendsto_const_nhds (x:=a)).mul ((tendsto_const_nhds.sub hc).pow 2)).mul
    (tendsto_const_nhds (x:=p'))).eventually (lt_mem_nhds
      (by simpa using hp : p<a*(1-0)^2*p'))
  have hx : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨δ,hδ,hc',h2',h3',h4'⟩ := (hx.and (h1.and (h2.and (h3.and h4)))).exists
  exact ⟨δ,hδ,ha.1,hc'.le,h2'.le,h3'.le,h4'.le⟩

theorem Motion.local_model (A : Motion E V) (hf : Admissible F p' ℓ) (hp' : 0 < p')
    (hl : ℓ < 0) (ha : a ∈ Ioo (0:ℝ) 1) (hp : p < a*p') :
    ∃ δ > 0, Local p ℓ a (A.fn F δ) (A.gr F δ) := by
  obtain ⟨K,hK⟩ := uniform_exists A F hf.pl hf.nn hp'
  obtain ⟨δ,hδ,hc⟩ := small_charge K hl ha hp
  exact ⟨δ,hδ.1,hK.local_model hf.lower hl.le (Ioc_subset_Icc_self hδ) hc⟩

#print axioms Motion.local_model
end PL01.Family.Remote
