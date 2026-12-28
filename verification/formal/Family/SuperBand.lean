import Family.Growth
import Family.Scalar
/-! Large PL parameters. Exact unit endpoint for all steps and the long-step branch when minima are unique. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

variable {p ℓ β : ℝ}

def cut (ℓ : ℝ) := (ℓ+√(1+(1-ℓ)^2))/2

lemma cut_spec (h : ℓ ≤ 1) :
    0 < cut ℓ ∧ cut ℓ ≤ 1 ∧ (ℓ ≤ cut ℓ) ∧ (cut ℓ=ℓ → ℓ=1) ∧
    ((β-ℓ)*(2*β-1) - (1-β)=(β-cut ℓ)*(2*β+√(1+(1-ℓ)^2)-ℓ)) := by
  have hp := Real.sqrt_nonneg (1+(1-ℓ)^2)
  have hs := Real.sq_sqrt (show 0 ≤ 1+(1-ℓ)^2 by positivity)
  have h1 : 1-ℓ < √(1+(1-ℓ)^2) := by nlinarith
  have h2 : 1 ≤ √(1+(1-ℓ)^2) := by nlinarith [sq_nonneg (1-ℓ)]
  have h3 : √(1+(1-ℓ)^2) ≤ 2-ℓ := by nlinarith
  unfold cut
  exact ⟨by linarith,by linarith,by linarith,by intro;linarith,by linarith only [hs]⟩

theorem super_sharp (hp : 1 ≤ p) (hℓ : 0 < ℓ) (hl : ℓ ≤ 1) :
    SharpBand (E:=E) p ℓ {β | 0 < β ∧ 2*β ≤ 1+ℓ}
      (fun β => ((1-β)/(p-(1-β)))^2) := by
  constructor
  · rintro A H β ⟨hb,hb'⟩ x y h
    exact h.largePL H (H.unique hℓ) hl hb' (by linarith)
  obtain ⟨A,H,ha,hb,hc⟩ := Scalar.model (s:=1) (p:=p) (t:=p) (by norm_num)
    (by linarith) le_rfl hp hl
  refine ⟨A,H,ha,hb,?_⟩
  intro β hh x
  dsimp only
  rw [show p-(1-β)=β+p-1 by ring,← neg_sub β 1,neg_div,neg_sq]
  exact hc β hh.1 x

theorem short_exact (hp : 0 < p) (hl : -1 ≤ ℓ) (hl' : ℓ ≤ 1) (hp' : ℓ ≤ p) :
    SharpBand (E:=E) p ℓ {β | cut ℓ ≤ β} (fun β => ((β-ℓ)/(β-ℓ+p))^2) := by
  constructor
  · rintro A H β hβ x y h
    obtain ⟨h0,_,h1,h2,h3⟩ := cut_spec (β:=β) hl'
    change cut ℓ ≤ β at hβ
    have hb := h0.trans_le hβ
    rcases (h1.trans hβ).eq_or_lt with he|he
    · have eq := h2 (le_antisymm (by linarith) h1)
      have e : β=1 := by linarith
      subst ℓ
      subst β
      simpa using h.largePL H (H.unique (by norm_num)) le_rfl
        (by norm_num) (by linarith)
    have hr := Real.sq_sqrt (show 0 ≤ 1+(1-ℓ)^2 by positivity)
    have hq : 1 ≤ √(1+(1-ℓ)^2) := by
      nlinarith [Real.sqrt_nonneg (1+(1-ℓ)^2),sq_nonneg (1-ℓ)]
    exact h.first_band H hb hl' (sub_pos.mpr he)
      (sub_nonneg.mp (h3.symm ▸ mul_nonneg (sub_nonneg.mpr hβ)
        (show 0 ≤ 2*β+√(1+(1-ℓ)^2)-ℓ by linarith)))
  obtain ⟨A,H,ha,hb,hc⟩ := Scalar.model (abs_le.mpr ⟨hl,hl'⟩) hp le_rfl hp' le_rfl
  refine ⟨A,H,ha,hb,?_⟩
  intro β hh x
  dsimp only
  rw [show β-ℓ+p=β+p-ℓ by ring]
  exact hc β ((cut_spec (β:=β) hl').1.trans_le hh) x

theorem unit_exact (hl : -1 ≤ ℓ) (hl' : ℓ ≤ 1) :
    SharpBand (E:=E) 1 ℓ {β | 0 < β ∧ β ≤ cut ℓ} (fun β => ((1-β)/β)^2) ∧
    SharpBand (E:=E) 1 ℓ {β | cut ℓ ≤ β} (fun β => ((β-ℓ)/(β-ℓ+1))^2) := by
  refine ⟨⟨?_,?_⟩,short_exact one_pos hl hl' hl'⟩
  · rintro A H β ⟨hb,hc⟩ x y h
    obtain ⟨_,h1,h2,h3,h4⟩ := cut_spec (β:=β) hl'
    rcases (hc.trans h1).eq_or_lt with he|he
    · exact (short_exact one_pos hl hl' hl').1 A H β (show cut ℓ ≤ β by linarith) x y h |>.trans
        (by
          have hs := Real.sq_sqrt (show 0 ≤ 1+(1-ℓ)^2 by positivity)
          unfold cut at hc
          have hl : ℓ=1 := by nlinarith
          simp [hl,he])
    rcases le_or_gt β (1/2) with hh|hh
    · exact h.noPL H.cvx H.nn hb hh
    apply h.unit_middle H hh he hl'
    have h0 : 0 ≤ 2*β+√(1+(1-ℓ)^2)-ℓ := by linarith [Real.sqrt_nonneg (1+(1-ℓ)^2)]
    rw [← sub_nonpos,h4]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) h0
  obtain ⟨A,H,ha,hb,hc⟩ := Scalar.model (s:=1) (t:=1) (by norm_num)
    one_pos le_rfl le_rfl hl'
  refine ⟨A,H,ha,hb,?_⟩
  intro β hh x
  have ht : ((1-β)/β)^2=((β-1)/(β+1-1))^2 := by
    rw [add_sub_cancel_right,← neg_sub β 1,neg_div,neg_sq]
  dsimp only
  rw [ht]
  exact hc β hh.1 x

#print axioms unit_exact
#print axioms super_sharp
#print axioms short_exact
end PL01.Family.PG
