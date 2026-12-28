import Papers.MapleStationary
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

variable {a b c d e r : ℝ} {f : ℝ → ℝ → ℝ}
def slope (f : ℝ → ℝ → ℝ) (a : ℝ) := deriv (fun t => f a (Plane.micro t)) 0
def Chosen (f : ℝ → ℝ → ℝ) (a : ℝ) :=
  slope f 1-slope f 0≠0 ∧ a=(0-slope f 0)/(slope f 1-slope f 0)

lemma Chosen.zero (C : Chosen f a)
    (h : ∀ t,HasDerivAt (f t) (b+c*t) 0) :
    HasDerivAt (f a) 0 0 := by
  have hd : HasDerivAt Plane.micro (1/512) 0 := by
    simpa only [mul_one] using! (hasDerivAt_id' (0:ℝ)).const_mul (1/512:ℝ)
  have hp (t : ℝ) : slope f t=(b+c*t)*(1/512) := by
    have hu : HasDerivAt (f t) (b+c*t) (Plane.micro 0) := by simpa [Plane.micro] using h t
    exact (hu.comp 0 hd).deriv
  have hq := (eq_div_iff C.1).mp C.2
  rw [hp,hp] at hq
  simpa only [show b+c*a=0 by linarith] using h a

lemma Chosen.congr {g : ℝ → ℝ → ℝ} (C : Chosen f a)
    (h : ∀ t, f t =ᶠ[𝓝 0] g t) : Chosen g a := by
  have hs (t : ℝ) : slope f t=slope g t := by
    apply EventuallyEq.deriv_eq
    have hm : Tendsto Plane.micro (𝓝 0) (𝓝 0) := by
      have hd : ContinuousAt Plane.micro (0:ℝ) := by unfold Plane.micro;fun_prop
      simpa [Plane.micro] using hd.tendsto
    exact (h t).comp_tendsto hm
  unfold Chosen at *
  rwa [← hs,← hs]

lemma Chosen.scale (C : Chosen f a) (hd : d≠0)
    {g : ℝ → ℝ → ℝ} (h : ∀ t, f t =ᶠ[𝓝 0] fun u => d*g t u) :
    Chosen g a := by
  have h' := C.congr (g:=fun t u => d*g t u) h
  let p := fun t u => d*g t u
  have hs (t : ℝ) : slope p t=d*slope g t := by
    exact deriv_const_mul_field (v:=fun u => g t (Plane.micro u)) (x:=(0:ℝ)) d
  change Chosen p a at h'
  unfold Chosen at *
  rw [hs,hs,← mul_sub] at h'
  refine ⟨right_ne_zero_of_mul h'.1,?_⟩
  rw [h'.2,zero_sub,zero_sub,← mul_neg,mul_div_mul_left _ _ hd]

end PL01.Family.TwoQuery.Slate.Motion
