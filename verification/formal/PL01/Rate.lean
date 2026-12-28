import PL01.Derivative
/-! Complete sharp normalized rate under PL for 0 < p < 1, 0 < h < 2. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {a z v h d p s : ℝ}

/-- Inverting the first increasing scalar function on its range. -/
def lowSolve (a d : ℝ) := if h : 0 < a ∧ 0 < d ∧ d ≤ critical a 0
  then (solve_low h.1 h.2.1 h.2.2).exists.choose else 0
/-- Inverting the second increasing scalar function on its range. -/
def critSolve (a d : ℝ) := if h : 0 < a ∧ critical a 0 ≤ d ∧ d < boundary a
  then (solve_critical h.1 h.2.1 h.2.2).exists.choose else 0

lemma lowSolve_spec (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ critical a 0) :
    lowSolve a d ∈ Ioc 0 (root a 0) ∧ lowD a (lowSolve a d) = d := by
  rw [lowSolve,dite_eq_left ⟨ha,hd,hd'⟩]
  exact (solve_low ha hd hd').exists.choose_spec
lemma critSolve_spec (ha : 0 < a) (hd : critical a 0 ≤ d) (hd' : d < boundary a) :
    0 ≤ critSolve a d ∧ critical a (critSolve a d) = d := by
  rw [critSolve,dite_eq_left ⟨ha,hd,hd'⟩]
  exact (solve_critical ha hd hd').exists.choose_spec

/-- The amplitude contraction. The objective gap contracts by its square. -/
def factor (a h : ℝ) :=
  if h ≤ 1 then 1-a/(1+a)*h
  else if h-1 < critical a 0 then lowR a (lowSolve a (h-1))
  else if h-1 < boundary a then rho a (critSolve a (h-1))
  else h-1

def rate (p h : ℝ) := factor (p/(1-p)) h ^ 2

lemma factor_low (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ critical a 0) :
    factor a (1+d) = lowR a (lowSolve a d) := by
  rw [factor,ite_eq_right (by linarith : ¬1+d ≤ 1),add_sub_cancel_left]
  rcases hd'.eq_or_lt with he|he
  · subst d
    have h := critical_lt ha (le_refl (0:ℝ))
    rw [ite_eq_right (lt_irrefl _),ite_eq_left h]
    have h1 := critSolve_spec ha le_rfl h
    have hz : critSolve a (critical a 0) = 0 := (critical_mono ha).injOn h1.1
      (le_refl (0:ℝ)) h1.2
    have h2 := lowSolve_spec ha hd le_rfl
    have hv : lowSolve a (critical a 0) = root a 0 :=
      (lowD_mono ha).injOn (Ioc_subset_Icc_self h2.1)
        (right_mem_Icc.mpr (root_pos ha le_rfl).le) (h2.2.trans (lowD_end ha).symm)
    rw [hz,hv,lowR_end ha]
  · rw [ite_eq_left he]

lemma factor_crit (ha : 0 < a) (hz : 0 ≤ z) :
    factor a (1+critical a z) = rho a z := by
  have h := (critical_mono ha).monotoneOn (le_refl (0:ℝ)) hz hz
  have hh := critical_lt ha hz
  have hs := critSolve_spec ha h hh
  have heq := (critical_mono ha).injOn hs.1 hz hs.2
  rw [factor,ite_eq_right (by linarith only [critical_pos ha hz] : ¬1+critical a z ≤ 1),
    add_sub_cancel_left,ite_eq_right h.not_gt,ite_eq_left hh,heq]

lemma factor_high (ha : 0 < a) (hh : boundary a ≤ h-1) : factor a h=h-1 := by
  have h0 := (critical_lt ha (le_refl (0:ℝ))).le.trans hh
  rw [factor,ite_eq_right (by linarith [boundary_pos ha] : ¬h ≤ 1),ite_eq_right h0.not_gt,ite_eq_right hh.not_gt]

theorem middle_pattern (ha : 0 < a) (hd : 0 < d) (hd' : d < boundary a) :
    Nonempty (Pattern a d (factor a (1+d))) := by
  rcases le_or_gt d (critical a 0) with h|h
  · rw [factor_low ha hd h]
    obtain ⟨hv,he⟩ := lowSolve_spec ha hd h
    have hh := low_pattern ha hv.1 hv.2
    rwa [he] at hh
  · obtain ⟨hz,he⟩ := critSolve_spec ha h.le hd'
    have hh := critical_case ha hz
    rw [← factor_crit ha hz,he] at hh
    exact hh

lemma quad_sharp (hs : 0 < s) (hs' : s ≤ 1) (hp : p ≤ s) (h : ℝ) :
    Sharp p h ((1-h*s)^2) := by
  let F := quad Plane hs.le hs'
  refine ⟨F,axes.e,quad_pl _ _ hp,?_,?_,?_,?_⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2
    positivity
  · exact ⟨0,by change s/2*‖(0:Plane)‖^2 = 0;simp⟩
  · change 0 < s/2*‖axes.e‖^2
    rw [axes.en]
    positivity
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he (v : Plane) : F.f (step F h v) = (1-h*s)^2*F.f v :=
        quad_step hs.le hs' v h
      rw [Function.iterate_succ_apply',he,ih,pow_succ' ((1-h*s)^2) n,mul_assoc]

lemma pl_ratio (ha : 0 < a) : 0 < a/(1+a) ∧ a/(1+a) < 1 :=
  ⟨by positivity,by rw [div_lt_iff₀ (by positivity)];linarith⟩

theorem normalized_rate (ha : 0 < a) (hh : 0 < h) (hh' : h < 2) :
    Exact (a/(1+a)) h (factor a h ^ 2) := by
  have ⟨hp,hp'⟩ := pl_ratio ha
  rcases le_or_gt h 1 with hl|hl
  · rw [factor,ite_eq_left hl,mul_comm (a/(1+a)) h]
    refine ⟨?_,quad_sharp hp hp'.le le_rfl h⟩
    intro E _ _ _ F pl hf
    exact iterate_bound (sq_nonneg _) (fun x => low_step hp hp' hh hl pl (hf x))
  rcases lt_or_ge (h-1) (boundary a) with hm|hm
  · obtain ⟨C⟩ := middle_pattern ha (sub_pos.mpr hl) hm
    have he := C.exact_rate
    rwa [add_sub_cancel] at he
  · rw [factor_high ha hm]
    have hd : h-1 ∈ Icc (0:ℝ) 1 := ⟨(sub_pos.mpr hl).le,by linarith⟩
    refine ⟨?_,?_⟩
    · intro E _ _ _ F pl hf
      apply iterate_bound (sq_nonneg _)
      intro x
      have hb := high_step ha hd ((boundary_cmp ha hd.1).mp hm) pl (hf x)
      rwa [add_sub_cancel] at hb
    · rw [show (h-1)^2 = (1-h*1)^2 by ring]
      exact quad_sharp zero_lt_one le_rfl hp'.le h

lemma convert_p (hp : 0 < p) (hp' : p < 1) : p/(1-p)/(1+p/(1-p))=p := by
  have h : 0 < 1-p := sub_pos.mpr hp'
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

theorem exact_rate (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2) :
    Exact p h (rate p h) := by
  have h1 := normalized_rate (div_pos hp (sub_pos.mpr hp')) hh hh'
  rw [convert_p hp hp'] at h1
  exact h1

#print axioms exact_rate
end PL01
