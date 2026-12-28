import Papers.OneQuery
/-! Exact optimal guarantees. Finite expected bounds require integrability of
the nonnegative loss. No independence of output coordinates is assumed. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.OneQuery
open Module MeasureTheory
variable {p ℓ e h R η : ℝ}

def guarantees (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p ℓ e : ℝ) : Set ℝ :=
  {R | ∃ (x : E) (out : ℝ → E → E),
    ∀ F r v, Instance F p ℓ e x r v → F.f (out r v) ≤ R}

lemma upper (H : Valid p ℓ) (he : 0 ≤ e) (h : ℝ)
    {F : Smooth E} {r : ℝ} {v : E} (t : Instance F p ℓ e 0 r v) :
    F.f (0-h • v) ≤ factorSq p ℓ h e := by
  have hb := line_upper (h:=h) H he t.1 t.2.2.2 le_rfl
  rwa [t.2.1,mul_one] at hb

theorem deterministic [FiniteDimensional ℝ E] (hd : 3 ≤ finrank ℝ E)
    (H : Valid p ℓ) (he : 0 ≤ e) (he' : e < 1) (B : Best p ℓ e h) :
    IsLeast (guarantees E p ℓ e) (factorSq p ℓ h e) := by
  refine ⟨⟨0,fun _ v => 0-h • v,fun _ _ _ => upper H he h⟩,?_⟩
  rintro R ⟨x,out,ho⟩
  obtain ⟨J,hx⟩ := Lift.hide_one (D:=Plane) x (by simpa [Plane] using hd)
  obtain ⟨F,G,w,hf,hg,hl⟩ := pair H he he' B J hx
  linarith only [hl (out (1+‖x‖^2/2) w),ho F _ _ hf,ho G _ _ hg]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Only the output is random, so the observation is independent of the seed.
The upper bound is realized by a deterministic linear rule. -/
def anchored (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p ℓ e : ℝ) : Set ℝ :=
  {R | ∃ out : ℝ → E → Ω → E, ∀ F r v, Instance F p ℓ e 0 r v →
     Integrable (fun ω => F.f (out r v ω)) μ ∧ (∫ ω, F.f (out r v ω) ∂μ) ≤ R}

lemma pair_integral {f g : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ b)
    (hg : Integrable g μ ∧ (∫ ω, g ω ∂μ) ≤ b)
    (h : ∀ ω, 2*a ≤ f ω + g ω) : a ≤ b := by
  have h0 : (∫ _ : Ω, 2*a ∂μ) ≤ ∫ ω, f ω + g ω ∂μ :=
    integral_mono (integrable_const _) (hf.1.add hg.1) h
  rw [integral_const,probReal_univ,one_smul,integral_add hf.1 hg.1] at h0
  linarith only [h0,hf.2,hg.2]

theorem fixed_query [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E)
    (H : Valid p ℓ) (he : 0 ≤ e) (he' : e < 1) (B : Best p ℓ e h) :
    IsLeast (anchored μ E p ℓ e) (factorSq p ℓ h e) := by
  refine ⟨⟨fun _ v _ => 0-h • v,?_⟩,?_⟩
  · intro F r v hF
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,probReal_univ,one_smul]
    exact upper H he h hF
  rintro R ⟨out,ho⟩
  obtain ⟨J⟩ := Lift.frame (D:=Plane) (E:=E) (by simpa [Plane] using hd)
  obtain ⟨F,G,w,hf,hg,hl⟩ := pair H he he' B J (map_zero _)
  exact pair_integral μ (ho F _ _ hf) (ho G _ _ hg) (fun ω => hl _)

end Relative.OneQuery
end PL01.Family
