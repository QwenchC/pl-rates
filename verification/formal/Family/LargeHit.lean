import Family.TwoPoints
/-! Equality at negative and large steps forces the upper energy ratio. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}

variable [CompleteSpace E] {F : Smooth E} {x y : E} {h : ℝ}

lemma propagate_tight {q : ℝ} (hq : 0 < q) (hd : q ≤ d) (hn : ∀ u, 0 ≤ F.f u)
    (x : E) (hb : F.f (x-(1+q) • F.g x) ≤ q^2*F.f x)
    (he : F.f (x-(1+d) • F.g x) = d^2*F.f x) :
    F.f (x-(1+q) • F.g x) = q^2*F.f x := by
  let y := x-(1+q) • F.g x
  have hu : ‖F.g y‖^2 ≤ 2*q^2*F.f x := (F.descent hn y).trans (by
    unfold y;linarith only [hb])
  have hv := F.descent hn x
  have hm : ‖F.g y‖*‖F.g x‖ ≤ 2*q*F.f x := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hu,mul_le_mul_of_nonneg_left hv (sq_nonneg q),
      sq_nonneg (‖F.g y‖-q*‖F.g x‖)]
  let t := d-q
  have ht := sub_nonneg.mpr hd
  have h1 := (le_abs_self _).trans (F.quadratic y (-(t • F.g x)))
  rw [show y+ -(t • F.g x) = x-(1+d) • F.g x by unfold y t;module,
    inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at h1
  have h2 := (neg_le_abs _).trans ((abs_real_inner_le_norm (F.g y) (F.g x)).trans hm)
  change F.f y ≤ _ at hb
  unfold t at h1
  change F.f y = _
  linarith only [he,hb,h1,mul_le_mul_of_nonneg_left h2 ht,mul_le_mul_of_nonneg_left hv (sq_nonneg (d-q))]


theorem high_speed (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (hd : boundary κ ≤ d) (hit : F.f (step F (1+d) x) = d^2*F.f x) :
    ‖F.g x‖^2=2*F.f x := by
  apply le_antisymm (F.descent hn x)
  by_contra! h
  obtain ⟨w,hw,_,hv⟩ := speed_init pl h
  have h1 := propagate_tight (boundary_pos κ) hd hn x (at_boundary κ pl hf hn x) hit
  have h2 := elementary_strict (boundary_pos κ) (boundary_k κ) hf pl hw hv
  rw [h1,boundary_eq,sub_self,zero_mul,zero_mul,zero_div] at h2
  linarith only [h2]

lemma full_speed (hf : Strong F κ.lower)
    (h0 : ‖F.g x‖^2=2*F.f x) (hy : y=step F h x) (hit : F.f y=(1-h)^2*F.f x) :
    ‖F.g y‖^2=2*F.f y := by
  have huu := slack_nn hf (upper_quad F x) y
  rw [slack,show y-(x-F.g x)=(1-h) • F.g x by rw [hy,step];module,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h0,hit] at huu
  have hq : κ.n*‖F.g y-(1-h) • F.g x‖^2 ≤ 0 := by linarith only [huu]
  have he := nonpos_of_mul_nonpos_right hq κ.npos
  have hz : F.g y=(1-h) • F.g x := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [he]))
  rw [hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h0,hit]
  ring

lemma large_hit (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (hh : h < 0 ∨ 1+boundary κ ≤ h)
    (hy : y=step F h x) (hit : F.f y=(1-h)^2*F.f x) :
    ‖F.g x‖^2=2*F.f x ∧ ‖F.g y‖^2=2*F.f y := by
  suffices h0 : ‖F.g x‖^2=2*F.f x from ⟨h0,full_speed hf h0 hy hit⟩
  rcases hh with hh|hh
  · apply le_antisymm (F.descent hn x)
    have hc : h*(2-h) < 0 := mul_neg_of_neg_of_pos hh (by linarith)
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hc)
    rw [hy] at hit
    linarith only [hit,descent_step F x h]
  exact high_speed pl hf hn (d:=h-1) (by linarith) (by
    rw [add_sub_cancel,← hy,hit];ring)

#print axioms large_hit
end PL01.Family
