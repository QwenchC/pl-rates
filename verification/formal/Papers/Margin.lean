import Papers.Template
/-! Uniformity on the annulus between the quadratic basin and the prescribed sphere. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 

def deficit (F : Smooth E) (p : ℝ) (y : E) := ‖F.g y‖^2-2*p*F.f y
def room (F : Smooth E) (p : ℝ) (o y : E) := (1-p)*‖y-o‖^2-‖F.g y-(y-o)‖^2
def relief (F : Smooth E) (p : ℝ) (o y : E) := max (deficit F p y) (room F p o y)

lemma continuous_relief : Continuous (relief F p o) := by
  have hc := F.cont
  have hf := F.cont_f
  unfold relief deficit room
  fun_prop

lemma annulus [FiniteDimensional ℝ E] (R r : ℝ) (hr : 0 < r)
    (hf : ∀ y, y ≠ o → 0 < relief F p o y) :
    ∃ c > 0, ∀ y, r ≤ ‖y-o‖ → ‖y-o‖ ≤ R → c*‖y-o‖^2 ≤ relief F p o y := by
  let K := closedBall o R \ ball o r
  have hc : IsCompact K := (isCompact_closedBall o R).diff isOpen_ball
  have hm (y : E) : y ∈ K ↔ ‖y-o‖ ≤ R ∧ r ≤ ‖y-o‖ := by
    simp [K,dist_eq_norm]
  rcases K.eq_empty_or_nonempty with he|he
  · refine ⟨1,one_pos,fun y h₁ h₂ => ?_⟩
    exact False.elim ((Set.notMem_empty y) (he ▸ (hm y).mpr ⟨h₂,h₁⟩))
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn he (continuous_relief (F:=F) (o:=o) (p:=p)).continuousOn
  have h0 := hf z (norm_sub_pos_iff.mp (hr.trans_le ((hm z).mp hz).2))
  have hR := hr.trans_le (((hm z).mp hz).2.trans ((hm z).mp hz).1)
  refine ⟨relief F p o z/R^2,by positivity,fun y h₁ h₂ => ?_⟩
  apply le_trans _ (isMinOn_iff.mp hmin y ((hm y).mpr ⟨h₂,h₁⟩))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
    (show 0 ≤ relief F p o z/R^2 by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))

lemma Template.uniform [FiniteDimensional ℝ E] (D : Template M o x B p H Q Y θ) (R : ℝ) :
    ∃ c > 0, ∀ y, ‖y-o‖ ≤ R → c*‖y-o‖^2 ≤ relief (Interp.smooth M) p o y := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp D.near
  have hf (y : E) (hy : y ≠ o) : 0 < relief (Interp.smooth M) p o y := by
    apply lt_max_iff.mpr
    by_cases hb : ‖M.grad y‖^2 ≤ 2*p*M.value y
    · exact Or.inr (sub_pos.mpr (D.contact y (D.positive y hy) hb))
    exact Or.inl (sub_pos.mpr (lt_of_not_ge hb))
  obtain ⟨c,hc,he⟩ := annulus R r hr hf
  have hp := D.data.hp.1
  have hp' := sub_pos.mpr D.data.hp.2
  refine ⟨min c (p*(1-p)),by positivity,fun y hy => ?_⟩
  rcases lt_or_ge ‖y-o‖ r with h1|h1
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    apply le_trans _ (le_max_right _ _)
    have hh := pow_le_pow_left₀ (norm_nonneg _) (h (y:=y) (by rwa [dist_eq_norm])) 2
    change _ ≤ (1-p)*‖y-o‖^2-‖M.grad y-(y-o)‖^2
    linarith only [hh]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (he _ h1 hy)

end PL01.Family.Ties
