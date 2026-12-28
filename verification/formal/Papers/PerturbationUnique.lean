import Papers.MissingTerm
import Papers.JointRuns
/-! Paper III §§4, 8. Exact criterion for the signed bound and uniqueness
of the repair when the two signs of the step perturbation are required. -/
open Real Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace PL01.Family.TwoQuery.Dual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a : ℝ} {P T : Law a} {g : Data E} {Q d β δ Δ η c w ζ : ℝ} {X Y : ℝ → E}

theorem Certificate.signed_iff (H : Certificate P T Q d β δ)
    (h : Probes g d β δ Δ (η+Δ*c)) (hx : Travel a (g 0) X) (hy : Travel a (g 1) Y) :
    (g 2).val-Q*(g 0).val+changeTerm P T g Δ η ≤ -charge P g 0 X-charge T g 1 Y ↔
      0 ≤ Δ*(P.U 2-c)*⟪(g 0).g,(g 2).g⟫ := by
  have he := H.original h
  rw [sumBill,travel_bill P g hx,travel_bill T g hy,changeTerm] at he
  unfold changeTerm
  constructor <;> intro hh <;> linarith only [he,hh]

/-- Zero-radius tests on the real line suffice. The paths here are allowed
to have negative slacks, as in the signed lemma. -/
theorem Certificate.unique_repair (H : Certificate P T Q d β δ) (hz : 0 < ζ) (w c : ℝ) :
    (∀ Δ : ℝ, Δ=ζ ∨ Δ= -ζ → ∀ (g : Data ℝ) (X Y : ℝ → ℝ),
      Probes g d β δ Δ (Δ*w+Δ*c) → Travel a (g 0) X → Travel a (g 1) Y →
      (g 2).val-Q*(g 0).val+changeTerm P T g Δ (Δ*w) ≤ -charge P g 0 X-charge T g 1 Y)
    ↔ c=P.U 2 := by
  constructor
  · intro h
    have test (Δ : ℝ) (he : Δ=ζ ∨ Δ= -ζ) : 0 ≤ Δ*(P.U 2-c) := by
      let v := δ-(Δ*w+Δ*c)
      let g := flatData d v Δ
      have hp : Probes g d β δ Δ (Δ*w+Δ*c) := by
        constructor <;> simp [g,flatData,v]
        ring
      have hx := flat_travel (a:=a) d v Δ 0
      have hy := flat_travel (a:=a) d v Δ 1
      have hr := (H.signed_iff hp hx hy).mp (h Δ he g _ _ hp hx hy)
      have hu : ⟪(g 0).g,(g 2).g⟫=1 := by change ⟪(1:ℝ),(1:ℝ)⟫=1;norm_num
      rwa [hu,mul_one] at hr
    have hs : ζ*(P.U 2-c)=0 := by
      linarith only [test _ (Or.inl rfl),test _ (Or.inr rfl)]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hz.ne')).symm
  rintro rfl Δ _ g X Y h hx hy
  exact (H.master h hx hy).le

end PL01.Family.TwoQuery.Dual
