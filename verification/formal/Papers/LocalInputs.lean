import Papers.LocalElimination
/-! II §12(ii). The two parameter cases have disjoint deep inputs.
The obstacle statement itself uses no transcendence theorem. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

lemma Separated.interior (H : Separated κ) (hd : d∈Ioo 0 (boundary κ)) (ha : IsAlgebraic ℚ d) :
    Transcendental ℚ (factor κ (1+d)^2) := by
  rcases le_total d (critical κ 0) with he|he
  · obtain ⟨hv,hw⟩ := lowSolve_spec κ hd.1 he
    rw [factor_low κ hd.1 he]
    exact H.low_value hv (by rwa [hw])
  obtain ⟨hz,hw⟩ := critSolve_spec κ he hd.2
  have hh := H.critical_value hz (hw.symm ▸ ha : IsAlgebraic ℚ (critical κ (critSolve κ d)))
  rwa [← factor_crit κ hz,hw] at hh


def Claim (H : Interior p l) : Prop :=
    (∀ h : ℝ, IsAlgebraic ℚ h → 1<h → h<1+boundary (param H) → Transcendental ℚ (rate p l h)) ∧
    Transcendental ℚ (bestStep p l) ∧ Transcendental ℚ (rate p l (bestStep p l))

theorem angular_reduction (H : Interior p l) (hp : IsAlgebraic ℚ p) (hl : IsAlgebraic ℚ l)
    (he : ¬Accept (param H).K) (hs₀ : ClearAngles (param H)) : Claim H := by
  unfold Claim
  let κ := param H
  have hd : Separated κ :=
    ⟨⟨alg_div hp (isAlgebraic_one.sub hp),alg_div hl.neg (isAlgebraic_one.sub hl)⟩,he,hs₀⟩
  have hs := (starStep_mem κ).1
  have hb : bestStep p l=starStep κ := by rw [bestStep,dite_eq_left H]
  rw [hb,rate_interior H (zero_lt_one.trans hs)]
  refine ⟨?_,hd.optimal_step,?_⟩
  · intro h hh h1 h2
    have hu := hd.interior (d:=h-1) ⟨sub_pos.mpr h1,by linarith⟩ (hh.sub isAlgebraic_one)
    rw [show 1+(h-1)=h by ring] at hu
    rwa [rate_interior H (zero_lt_one.trans h1)]
  rw [starStep,factor_crit _ (star_spec κ).1.le]
  exact hd.optimal_value


lemma param_zero (H : Interior p l) : (param H).m=0 ↔ l=0 := by
  have hd := sub_pos.mpr (H.hl'.trans H.hp')
  change -l/(1-l)=0 ↔ l=0
  simp [div_eq_zero_iff,hd.ne']

lemma angle_irrational (H : Interior p l) (he : ¬Accept (param H).K) (hn : l≠0) :
    Irrational (param H).K := by
  have hm := mt (param_zero H).mp hn
  by_contra hi
  apply he
  refine ⟨hi,?_⟩
  intro h
  have hh := (param H).Krel
  rw [h,Param.A] at hh
  exact hm (by linarith)

theorem angle_obstruction (H : Interior p l) (hp : IsAlgebraic ℚ p) (hl : IsAlgebraic ℚ l)
    (he : ¬Accept (param H).K) (hc : ¬Claim H) :
    ∃ t∈Ioo (0:ℝ) (π/2), AngleNumber t ∧
      ((l=0 ∧ IsAlgebraic ℚ t) ∨
       (l≠0 ∧ Irrational (param H).K ∧ AngleNumber ((param H).K*t))) := by
  by_contra h
  apply hc
  apply angular_reduction H hp hl he
  intro t ht ha
  constructor
  · intro hm hv
    exact h ⟨t,ht,ha,Or.inl ⟨(param_zero H).mp hm,hv⟩⟩
  intro hm hv
  have hn := mt (param_zero H).mpr hm
  exact h ⟨t,ht,ha,Or.inr ⟨hn,angle_irrational H he hn,hv⟩⟩

theorem flat_only (H : Interior p 0) (hp : IsAlgebraic ℚ p)
    (hh : HermiteLindemann) : Claim H := by
  have hm := (param_zero H).mpr rfl
  have hk : ¬Accept (param H).K := by
    intro ha
    exact ha.2 (Param.zero_m hm).2
  by_contra hc
  obtain ⟨t,ht,ha,h|h⟩ := angle_obstruction H hp isAlgebraic_zero hk hc
  · exact ha.no_flat hh ht.1 h.2
  exact h.1 rfl

theorem mixed_only (H : Interior p l) (hp : IsAlgebraic ℚ p) (hl : IsAlgebraic ℚ l)
    (he : ¬Accept (param H).K) (hn : l≠0) (hs : GelfondSchneider) : Claim H := by
  have ha : Arithmetic (param H) :=
    ⟨alg_div hp (isAlgebraic_one.sub hp),alg_div hl.neg (isAlgebraic_one.sub hl)⟩
  by_contra hc
  obtain ⟨t,ht,h,hx|hx⟩ := angle_obstruction H hp hl he hc
  · exact hn hx.1
  exact h.no_turn hs ht ha.knum hx.2.1 hx.2.2

end PL01.Family.RealSigns.Rates
