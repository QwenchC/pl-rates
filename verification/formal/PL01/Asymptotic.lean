import PL01.Orbit
/-! Pointwise asymptotic behavior and the finite-horizon supremum need not agree. -/
open Set Filter Real
open scoped Topology ContDiff
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {o x : E} {p h : ℝ}

def EventuallyRate (F : Smooth E) (x : E) (h b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    F.f ((step F h)^[n+1] x) ≤ (b+ε)*F.f ((step F h)^[n] x)

theorem regular_limit (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2)
    (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    ∃ o, Tendsto (fun n => (step F h)^[n] x) atTop (𝓝 o) ∧ F.f o=0 ∧
      (DifferentiableAt ℝ F.g o → EventuallyRate F x h (scRate p h)) := by
  obtain ⟨u,hu,hf,hd⟩ := orbit_limit hp hp' hh hh' pl hn x
  refine ⟨u,hu,hf,?_⟩
  intro hH η hη
  have hv := hH.hasFDerivAt
  have hM := at_min_model hp pl hn hf hv
  have hr : 0 < reach p h := by
    have ht := sub_pos.mpr (envelope_lt hp hh hh')
    unfold reach
    positivity
  let ε := η/(11*reach p h)
  have he : 0 < ε := by unfold ε; positivity
  have heq : 11*ε*reach p h=η := by unfold ε; field_simp
  obtain ⟨δ,hδ,hl⟩ := local_linear (grad_zero F hn hf) hv he
  have h₁ : Tendsto (fun n => 3*‖(step F h)^[n] x-u‖) atTop (𝓝 0) := by
    simpa using ((hu.sub_const u).norm.const_mul 3)
  filter_upwards [h₁.eventually (gt_mem_nhds hδ)] with n ht
  rw [Function.iterate_succ_apply',add_mul]
  refine (step_error hh hh' hn hf hM he.le hl ht).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (hd n) (by positivity : 0 ≤ 11*ε)).trans
    (by rw [← mul_assoc,heq])

lemma sc_pos (hp' : p < 1) (hh : 0 < h) : 0 < scRate p h := by
  apply sq_pos_of_pos
  rcases lt_or_ge 1 h with he|he
  · exact lt_of_lt_of_le (sub_pos.mpr he) (le_max_right _ _)
  · exact lt_of_lt_of_le (sub_pos.mpr ((mul_lt_of_lt_one_left hh hp').trans_le he))
      (le_max_left _ _)

lemma EventuallyRate.ge {b r : ℝ} (hb : EventuallyRate F x h b) (hr : 0 < r)
    (hx : 0 < F.f x) (he : ∀ n, F.f ((step F h)^[n] x)=r^n*F.f x) : r ≤ b := by
  by_contra! hu
  obtain ⟨n,hn⟩ := (hb ((r-b)/2) (by linarith)).exists
  rw [he,he,pow_succ',mul_assoc] at hn
  have h₁ := le_of_mul_le_mul_right hn (mul_pos (pow_pos hr n) hx)
  linarith only [h₁,hu]

theorem singular_limit (hp : 0 < p) (hp' : p < 1) (hh : 1 < h)
    (hb : h < 1+boundary (p/(1-p))) (pl : PL F p) (hn : ∀ u, 0 ≤ F.f u)
    (hx : 0 < F.f x) (he : ∀ n, F.f ((step F h)^[n] x)=(rate p h)^n*F.f x) :
    ∃ o, Tendsto (fun n => (step F h)^[n] x) atTop (𝓝 o) ∧ F.f o=0 ∧
      ¬ DifferentiableAt ℝ F.g o := by
  have h0 := zero_lt_one.trans hh
  have h2 : h < 2 := by linarith only [hb,boundary_lt (div_pos hp (sub_pos.mpr hp'))]
  obtain ⟨u,hu,hf,hg⟩ := regular_limit hp hp' h0 h2 pl hn x
  have hg' := strict_gap hp hp' hh hb
  exact ⟨u,hu,hf,fun ht => hg'.not_ge ((hg ht).ge ((sc_pos hp' h0).trans hg') hx he)⟩

def eventualBounds (p h : ℝ) : Set ℝ :=
  {b | ∀ F : Smooth Plane, ContDiff ℝ ∞ F.f → PL F p → (∀ x, 0 ≤ F.f x) →
    ∀ x, EventuallyRate F x h b}

/-- If the instance is fixed before taking the asymptotic rate, the optimal
bound for the infinitely differentiable class is the strongly convex factor. -/
theorem asymptotic_sharp (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2) :
    IsLeast (eventualBounds p h) (scRate p h) := by
  constructor
  · intro G hg pl hn z
    obtain ⟨u,_,_,ht⟩ := regular_limit hp hp' hh hh' pl hn z
    exact ht (smooth_diff hg u)
  · intro b hb
    have ex : ∃ s : ℝ, p ≤ s ∧ s ≤ 1 ∧ scRate p h = (1-h*s)^2 := by
      unfold scRate
      rcases le_total (1-p*h) (h-1) with H|H
      · rw [max_eq_right H]
        exact ⟨1,hp'.le,le_rfl,by ring⟩
      · rw [max_eq_left H]
        exact ⟨p,le_rfl,hp'.le,by ring⟩
    obtain ⟨s,hs,hs',he⟩ := ex
    have hs₀ := hp.trans_le hs
    let G := quad Plane hs₀.le hs'
    have hg : ContDiff ℝ ∞ G.f := contDiff_const.mul (contDiff_id.norm_sq ℝ)
    have hn (z : Plane) : 0 ≤ G.f z := by change 0 ≤ s/2*‖z‖^2;positivity
    have hx : 0 < G.f axes.e := by
      change 0 < s/2*‖axes.e‖^2
      rw [axes.en]
      positivity
    apply (hb G hg (quad_pl _ _ hs) hn axes.e).ge (sc_pos hp' hh) hx
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm (u : Plane) : G.f (step G h u) = scRate p h*G.f u := by
        rw [he]
        exact quad_step hs₀.le hs' u h
      rw [Function.iterate_succ_apply',hm,ih,pow_succ',mul_assoc]

variable {L μ γ f₀ : ℝ} {f : E → ℝ} {g : E → E}
theorem asymptotic_global (hV : Valid L μ γ) (B : Objective f g L μ f₀) (x : E) :
    ∃ u : E, Tendsto (fun n => (gd γ g)^[n] x) atTop (𝓝 u) ∧ f u=f₀ ∧
      (DifferentiableAt ℝ g u → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        f ((gd γ g)^[n+1] x)-f₀ ≤ (scRate (μ/L) (γ*L)+ε)*(f ((gd γ g)^[n] x)-f₀)) := by
  have hL := hV.pos
  obtain ⟨u,hu,hf,hg⟩ := regular_limit (div_pos hV.1 hL) ((div_lt_one hL).mpr hV.2.1)
    (mul_pos hV.2.2.1 hL) hV.2.2.2 (B.normalized_pl hL) (B.normalized_nn hL) x
  rw [B.step_eq] at hu
  refine ⟨u,hu,?_,?_⟩
  · change L⁻¹*(f u-f₀)=0 at hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (inv_pos.mpr hL).ne')
  · intro hd ε he
    have ht := hg (hd.const_smul L⁻¹) ε he
    rw [B.step_eq] at ht
    filter_upwards [ht] with n hn
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hL)
    rw [mul_left_comm L⁻¹ (scRate (μ/L) (γ*L)+ε)]
    exact hn

#print axioms asymptotic_global
#print axioms asymptotic_sharp
#print axioms singular_limit
end PL01
