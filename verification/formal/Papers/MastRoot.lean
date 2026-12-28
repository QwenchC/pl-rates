import Papers.MastContact
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma tangent_zero_axes {f : E × G → ℝ} (h : DifferentiableAt ℝ f 0)
    (hl : ∀ x,f (x,0)=0) (hr : ∀ x,f (0,x)=0) :
    HasFDerivAt f (0 : E × G →L[ℝ] ℝ) 0 := by
  apply h.hasFDerivAt.congr_fderiv
  have aux (v : E × G) (hv : ∀ t : ℝ,f (t • v)=0) : fderiv ℝ f 0 v=0 := by
    have hd := deriv_ray h.hasFDerivAt v
    simp only [zero_add,hv] at hd
    exact hd.unique (hasDerivAt_const _ _)
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  rw [show (x,y)=(x,0)+(0,y) by ext <;> simp,map_add,
      aux (x,0) (by intro t;simpa using hl (t • x)),aux (0,y) (by intro t;simpa using hr (t • y))]
  simp

lemma root_transfer {J H P : E → ℝ} (h₁ : DifferentiableAt ℝ H x₀)
    (h₂ : DifferentiableAt ℝ P x₀) (hp : 0<τ) (he : H x₀=τ^2/2) (hg : P x₀=τ^2/2)
    (h : HasFDerivAt (fun x => J x+a*(H x-P x)) (0 : E →L[ℝ] ℝ) x₀) :
    HasFDerivAt (fun x => J x+(√2*τ*a)*((√(2*H x)-√(2*P x))/√2))
      (0 : E →L[ℝ] ℝ) x₀ := by
  have hu : 0<2*H x₀ := by rw [he];positivity
  have hv : 0<2*P x₀ := by rw [hg];positivity
  let F := fun x => √(2*H x)
  let B := fun x => √(2*P x)
  have hf : DifferentiableAt ℝ F x₀ := (h₁.const_mul 2).sqrt hu.ne'
  have hb : DifferentiableAt ℝ B x₀ := (h₂.const_mul 2).sqrt hv.ne'
  have ef : F x₀=τ := by unfold F;rw [he,mul_div_cancel₀ _ (by norm_num),sqrt_sq hp.le]
  have eb : B x₀=τ := by unfold B;rw [hg,mul_div_cancel₀ _ (by norm_num),sqrt_sq hp.le]
  let g := fun x => a*(F x-B x)
  let u := fun x => τ-(F x+B x)/2
  have hd : DifferentiableAt ℝ g x₀ := (hf.sub hb).const_mul _
  have hc : DifferentiableAt ℝ u x₀ := by unfold u;fun_prop
  have H₀ : HasFDerivAt (fun x => g x*u x) (0 : E →L[ℝ] ℝ) x₀ := by
    have m := hd.hasFDerivAt.mul hc.hasFDerivAt
    have h₀ : g x₀=0 := by simp [g,ef,eb]
    have h₄ : u x₀=0 := by unfold u;rw [ef,eb];ring
    simp only [h₀,h₄,zero_smul,zero_add] at m
    exact m
  have m := h.add H₀
  rw [add_zero] at m
  apply m.congr_of_eventuallyEq
  filter_upwards [((h₁.continuousAt.const_mul 2).eventually (lt_mem_nhds hu)),
    ((h₂.continuousAt.const_mul 2).eventually (lt_mem_nhds hv))] with x hH hP
  simp only [Pi.add_apply,g,u,F,B]
  rw [show √(2:ℝ)*τ*a*((√(2*H x)-√(2*P x))/√2)=
      τ*a*(√(2*H x)-√(2*P x)) by
        have : 0<√(2:ℝ) := by positivity
        field_simp]
  linear_combination a/2*sq_sqrt hH.le-a/2*sq_sqrt hP.le

end PL01.Family.Coin.Fixed.Core.Star
