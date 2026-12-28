import Papers.ShoalHessian
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

lemma quote_near0 (hn : 2≤N) (R : Device N k) :
    ∀ᶠ P in 𝓝 (typical N k),quoteAt R (0,P)=linearCash N (bill0 P.1) := by
  have h : Tendsto (fun P => arrange (0,P)) (𝓝 (typical N k)) (𝓝 (refPt (share N) (origin N k))) :=
    (arrange_cda (atZero N k)).continuousAt.tendsto.comp
      (show ContinuousAt (fun P => ((0:ℝ),P)) (typical N k) by fun_prop)
  have h₀ := (cap_strict hn R).cont
  have he : ∀ᶠ P in 𝓝 (typical N k),0<cap R (0,P) :=
    ((show ContinuousAt (fun P => ((0:ℝ),P)) (typical N k) by fun_prop).eventually
      (h₀.eventually (lt_mem_nhds (zero_mass hn R))))
  filter_upwards [h.eventually R.path,he] with P hx hp
  exact price_flat R P hx.1 hp

lemma differential_eq (hn : 2≤N) (R : Device N k) (h : symm X.1) :
    differential R X X= -4*curve X.1+8*drift X.1^2 := by
  have h0 : 0<N := by omega
  have hr : HasDerivAt (fun t : ℝ => seed N+t • X.1) X.1 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const X.1).const_add (seed N)
  have hc : ContinuousAt (fun t : ℝ => typical N k+t • X) 0 := by fun_prop
  have hc' := hc.tendsto
  simp only [zero_smul,add_zero] at hc'
  have hv := flat_d hr (by simp) h0 h
  have ha : HasFDerivAt (quoteAt R) (fderiv ℝ (quoteAt R) (atZero N k)) (atZero N k) :=
    (q_strict hn R).choose_spec.hasFDerivAt.differentiableAt.hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => quoteAt R (0,typical N k+t • X)) (differential R X) 0 := by
    have e := deriv_ray ha (0,X)
    simpa [atZero,differential] using e
  have h₂ := h₁.clm_apply (hasDerivAt_const 0 X)
  simp only [map_zero,add_zero] at h₂
  refine h₂.unique (hv.congr_of_eventuallyEq ?_)
  filter_upwards [hc'.eventually (quote_near0 hn R)] with t ht
  rw [ht,cash_flat]
  rfl

end PL01.Family.Coin.Fixed.Core.Star
