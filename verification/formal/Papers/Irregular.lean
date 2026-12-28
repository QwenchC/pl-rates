import Papers.NoTouch
import Family.ShortHit
import Papers.AnalyticSharp
/-! Paper I, regularity obstruction at each preterminal point. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {κ : Param} {F : Smooth E} {x y v : E} {H : E →L[ℝ] E} {p h ℓ z r d : ℝ}

lemma irregular_param (pl : PL F κ.p) (hl : Strong F κ.lower)
    (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x) (hd : 0 < d) (hd' : d < boundary κ)
    (hit : F.f (step F (1+d) x) = factor κ (1+d)^2*F.f x) :
    ¬ DifferentiableAt ℝ F.g x := by
  rcases le_or_gt d (critical κ 0) with hu|hu
  · obtain ⟨h1,h2⟩ := short_hit pl hl hx hd hu rfl hit
    have hgp := middle_gap κ (show 1<1+d by linarith) (by linarith)
    rw [add_sub_cancel_left,max_lt_iff] at hgp
    have hr := hd.trans hgp.2
    have hg : 0 < ‖F.g x‖ := by
      have ha := κ.pl_pos
      have hb : 0 < ‖F.g x‖^2 := by rw [h1]; positivity
      exact lt_of_le_of_ne (norm_nonneg _) (by intro e;rw [← e] at hb;norm_num at hb)
    have B : Attains F x (1+d) (factor κ (1+d)) := by
      refine ⟨fun z => ?_,hit⟩
      simpa using (normalized_rate κ (by positivity : 0 < 1+d)).upper F pl hl hn z 1
    intro hh
    apply B.exclude_active hh.hasFDerivAt pl h1.symm hg _ hr
    · rw [abs_lt]
      exact ⟨by linarith only [hgp.2,mul_lt_mul_of_pos_right κ.pl_lt (by positivity : 0 < 1+d)],hgp.1⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mp
    rw [h2,hit,mul_pow,h1]
    ring
  obtain ⟨hz,he⟩ := critSolve_spec κ hu.le hd'
  have hp : 0 < critSolve κ d := hz.lt_of_ne (by
    intro hzero
    rw [← hzero] at he
    exact hu.ne he)
  have hf := factor_crit κ hz
  rw [he] at hf
  have A : Peak κ (critSolve κ d) F x (step F (1+d) x) :=
    ⟨hp,pl,hl,hn,hx,by rw [he],by rw [hit,hf]⟩
  exact A.irregular

theorem irregular (hi : Interior p ℓ) (h1 : 1 < h) (h2 : h < 1+boundary (param hi))
    (pl : PL F p) (hl : Strong F ℓ) (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x)
    (hit : F.f (step F h x) = rate p ℓ h*F.f x) : ¬ DifferentiableAt ℝ F.g x := by
  rw [rate_interior hi (zero_lt_one.trans h1)] at hit
  exact irregular_param (κ:=param hi) (by rwa [param_p]) (by rwa [param_lower]) hn hx
    (sub_pos.mpr h1) (by linarith only [h2]) (by rwa [add_sub_cancel])

lemma all_hit (H : Valid p ℓ) (pl : PL F p) (hl : Strong F ℓ) (hn : ∀ u, 0 ≤ F.f u)
    (hr : 0 < rate p ℓ h) {N : ℕ}
    (hit : F.f ((step F h)^[N] x) = rate p ℓ h^N*F.f x) {i : ℕ} (hi : i ≤ N) :
    F.f ((step F h)^[i] x) = rate p ℓ h^i*F.f x := by
  apply le_antisymm ((exact_rate H h).upper F pl hl hn x i)
  have hu := (exact_rate H h).upper F pl hl hn ((step F h)^[i] x) (N-i)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi,hit] at hu
  apply le_of_mul_le_mul_left _ (pow_pos hr (N-i))
  rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel hi]

theorem irregular_orbit (hi : Interior p ℓ) (h1 : 1 < h) (h2 : h < 1+boundary (param hi))
    (pl : PL F p) (hl : Strong F ℓ) (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x) {N : ℕ}
    (hit : F.f ((step F h)^[N] x) = rate p ℓ h^N*F.f x) {i : ℕ} (hi' : i < N) :
    ¬ DifferentiableAt ℝ F.g ((step F h)^[i] x) := by
  have hr : 0 < rate p ℓ h := (show 0 ≤ scRate p h from sq_nonneg _).trans_lt (strict_gap hi h1 h2)
  have h0 := all_hit hi.valid pl hl hn hr hit hi'.le
  have hs := all_hit hi.valid pl hl hn hr hit (Nat.succ_le_iff.mpr hi')
  rw [Function.iterate_succ_apply',pow_succ',mul_assoc,← h0] at hs
  exact irregular hi h1 h2 pl hl hn (h0.symm ▸ mul_pos (pow_pos hr i) hx) hs

end PL01.Family
