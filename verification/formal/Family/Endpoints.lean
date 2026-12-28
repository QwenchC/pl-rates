import Family.Rate
/-! Endpoints p = 1 and ℓ = p. Include all real stepsizes. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {p ℓ h : ℝ}

structure Valid (p ℓ : ℝ) : Prop where
  hp : 0 < p
  hp' : p ≤ 1
  hl : -1 ≤ ℓ
  hl' : ℓ ≤ p

structure Interior (p ℓ : ℝ) : Prop where
  hp : 0 < p
  hp' : p < 1
  hl : -1 ≤ ℓ
  hl' : ℓ < p

lemma Interior.valid (h : Interior p ℓ) : Valid p ℓ := ⟨h.hp,h.hp'.le,h.hl,h.hl'.le⟩

def param (h : Interior p ℓ) : Param where
  a := p/(1-p)
  m := -ℓ/(1-ℓ)
  ha := div_pos h.hp (sub_pos.mpr h.hp')
  hm := by
    rw [div_le_iff₀ (sub_pos.mpr (h.hl'.trans h.hp'))]
    linarith only [h.hl]
  hA := by
    have := sub_pos.mpr h.hp'
    have := sub_pos.mpr (h.hl'.trans h.hp')
    field_simp
    linarith only [h.hl']

lemma param_p (h : Interior p ℓ) : (param h).p=p := convert_p h.hp h.hp'
lemma param_lower (h : Interior p ℓ) : (param h).lower=ℓ := by
  have := sub_pos.mpr (h.hl'.trans h.hp')
  change -(-ℓ/(1-ℓ))/(1- -ℓ/(1-ℓ))=ℓ
  have hn : 0 < 1- -ℓ/(1-ℓ) := (param h).hn
  rw [div_eq_iff hn.ne']
  field_simp
  ring

open scoped Classical in
def rate (p ℓ h : ℝ) := if h ≤ 0 then (1-h)^2 else
  if H : Interior p ℓ then factor (param H) h ^ 2 else scRate p h

lemma rate_interior (H : Interior p ℓ) (hh : 0 < h) :
    rate p ℓ h = factor (param H) h ^ 2 := by
  rw [rate,ite_eq_right hh.not_ge,dite_eq_left H]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : Smooth E}

lemma outside (hh : h ≤ 0 ∨ 2 ≤ h) (hn : ∀ x, 0 ≤ F.f x) (x : E) :
    F.f (step F h x) ≤ (1-h)^2*F.f x := by
  have hc : h*(2-h) ≤ 0 := by
    rcases hh with hh|hh
    · exact mul_nonpos_of_nonpos_of_nonneg hh (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith only [descent_step F x h,mul_le_mul_of_nonpos_left (F.descent hn x) hc]

lemma endpoint_one (pl : PL F 1) (hn : ∀ x, 0 ≤ F.f x) (x : E) (h : ℝ) :
    F.f (step F h x) ≤ (1-h)^2*F.f x := by
  have he : ‖F.g x‖^2=2*F.f x := le_antisymm (F.descent hn x) (by simpa using pl x)
  have h1 := descent_step F x h
  rw [he] at h1
  linarith only [h1]

lemma sc_one (h : ℝ) : scRate 1 h=(1-h)^2 := by
  unfold scRate
  rw [one_mul]
  rcases le_total (1-h) (h-1) with h1|h1
  · rw [max_eq_right h1];ring
  · rw [max_eq_left h1]

lemma strong_exact (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) :
    Exact p p h (scRate p h) := by
  rcases lt_or_ge h 2 with hh'|hh'
  · constructor
    · intro E _ _ _ F pl hl hn x n
      obtain ⟨v,_,hv,_⟩ := orbit_limit hp hp' hh hh' pl hn x
      exact iterate_bound (sq_nonneg _) (hl.bound hp hp' hn hv hh hh') x n
    · unfold scRate
      rcases le_total (h-1) (1-p*h) with h1|h1
      · rw [max_eq_left h1,mul_comm p h]
        exact quad_sharp le_rfl hp hp'.le le_rfl h
      rw [max_eq_right h1,show (h-1)^2=(1-h*1)^2 by ring]
      exact quad_sharp le_rfl zero_lt_one le_rfl hp'.le h
  have he : scRate p h = (1-h)^2 := by
    rw [scRate,max_eq_right (by linarith only [hh',mul_pos hp hh] : 1-p*h ≤ h-1)]
    ring
  rw [he]
  refine ⟨?_,by simpa only [mul_one] using quad_sharp (le_refl p) zero_lt_one le_rfl hp'.le h⟩
  intro E _ _ _ F _ _ hn
  exact iterate_bound (sq_nonneg _) (outside (Or.inr hh') hn)

theorem exact_rate (H : Valid p ℓ) (h : ℝ) : Exact p ℓ h (rate p ℓ h) := by
  unfold rate
  rcases le_or_gt h 0 with hh|hh
  · rw [ite_eq_left hh]
    refine ⟨?_,by simpa only [mul_one] using quad_sharp H.hl' zero_lt_one le_rfl H.hp' h⟩
    intro E _ _ _ F _ _ hn
    exact iterate_bound (sq_nonneg _) (outside (Or.inl hh) hn)
  rw [ite_eq_right hh.not_ge]
  by_cases hi : Interior p ℓ
  · rw [dite_eq_left hi]
    have he := normalized_rate (param hi) hh
    rwa [param_p,param_lower] at he
  rw [dite_eq_right hi]
  rcases H.hp'.eq_or_lt with he|he
  · subst p
    rw [sc_one]
    refine ⟨?_,by simpa only [mul_one] using quad_sharp H.hl' zero_lt_one le_rfl le_rfl h⟩
    intro E _ _ _ F pl _ hn
    exact iterate_bound (sq_nonneg _) (fun x => endpoint_one pl hn x h)
  have he' : ℓ=p := H.hl'.eq_or_lt.resolve_right (fun hl => hi ⟨H.hp,he,H.hl,hl⟩)
  subst ℓ
  exact strong_exact H.hp he hh

#print axioms exact_rate
end PL01.Family
