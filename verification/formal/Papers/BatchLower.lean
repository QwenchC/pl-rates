import Papers.BatchStep
/-! Paper VI. Lower certificate uniform in the branch weights, with f(0)=1. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle.Ill.Batch
open Module Submodule
variable {ε κ H s t z : ℝ} {n k b : ℕ} {q r v w p : ℝ}
variable {ι : Type v} {M : ι → Alg E}

variable [FiniteDimensional ℝ E]

theorem inside (hv : 0 < v) (hw : 0 < w) (B : Budget M k b)
    (hd : cap k b n ≤ finrank ℝ E) :
    ∃ r, Game M n k b (v+n*w) ((share w^2)^n*share v) r := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
    exact ⟨_,initial hv B hd⟩
  | succ n ih =>
    obtain ⟨r,t⟩ := ih (by rw [cap_step] at hd;omega)
    have he := share_pos hv
    have hl := share_pos hw
    have u := advance t B (by positivity) hw hd
    rw [show v+((n+1:ℕ):ℝ)*w=v+n*w+w by push_cast;ring,pow_succ',mul_assoc]
    exact ⟨_,u⟩

theorem product_game (h : 0 < ε) (B : Budget M k b)
    (hd : cap k b (n+1) ≤ finrank ℝ E) :
    ∃ F : Smooth E, Coin.ConvexPL (1/(1+ε)) F ∧ F.f 0=1 ∧ (∃! x,F.f x=0) ∧
      ∀ i, product (wide ε n) (narrow ε n) n ≤ F.f (query F (M i) (n+1)) := by
  obtain ⟨hv,hw,he⟩ := allocations h n
  have hx := share_pos hv
  have hy := share_pos hw
  obtain ⟨r,t⟩ := inside hv hw B (show cap k b n ≤ finrank ℝ E by rw [cap_step] at hd;omega)
  have u := advance t B (by positivity) hv hd
  rw [show wide ε n+n*narrow ε n+wide ε n=ε by linarith only [he]] at u
  obtain ⟨F,hF,h0,hu,hb⟩ := u.finish
  refine ⟨F,hF,h0,hu,fun i => le_of_eq_of_le ?_ (hb i)⟩
  unfold product
  ring

def floorRate (p : ℝ) (n : ℕ) := 1-2*(mass n)^2*(p/(1-p))

theorem bound (hp : 0<p) (ht : p<1) (B : Budget M k b) (hd : cap k b (n+1) ≤ finrank ℝ E) :
    ∃ F : Smooth E, Coin.ConvexPL p F ∧ F.f 0=1 ∧ (∃! x,F.f x=0) ∧
      ∀ i, floorRate p n ≤ F.f (query F (M i) (n+1)) := by
  have ht' := sub_pos.mpr ht
  have h := div_pos ht' hp
  obtain ⟨F,hF,h0,hu,hb⟩ := product_game h B hd
  have he : 1/(1+(1-p)/p) = p := by field_simp;ring
  rw [he] at hF
  refine ⟨F,hF,h0,hu,fun i => le_of_eq_of_le ?_ ((linear_lower h n).trans (hb i))⟩
  unfold floorRate
  field_simp

theorem all_finite [Fintype ι] (hp : 0<p) (ht : p<1) (M : ι → Alg E)
    (hd : (Fintype.card ι + 1)*(n+2) ≤ finrank ℝ E) :
    ∃ F : Smooth E, Coin.ConvexPL p F ∧ F.f 0=1 ∧ (∃! x,F.f x=0) ∧
      ∀ i, floorRate p n ≤ F.f (query F (M i) (n+1)) :=
  bound hp ht (unrestricted M) (by rw [cap]; convert hd using 1;ring)

theorem all_span (hp : 0<p) (ht : p<1) (h : ∀ i, Spans (M i)) (hd : n+2 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Coin.ConvexPL p F ∧ F.f 0=1 ∧ (∃! x,F.f x=0) ∧
      ∀ i, floorRate p n ≤ F.f (query F (M i) (n+1)) :=
  bound hp ht (span_budget h) (by simp only [cap,zero_add,one_mul];omega)

theorem finite_expectation [Fintype ι] (hp : 0<p) (ht : p<1) (M : ι → Alg E)
    (hd : (Fintype.card ι + 1)*(n+2) ≤ finrank ℝ E) :
    ∃ F : Smooth E, Coin.ConvexPL p F ∧ F.f 0=1 ∧ (∃! x,F.f x=0) ∧
      ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        floorRate p n ≤ ∑ i, c i * F.f (query F (M i) (n+1)) := by
  obtain ⟨F,hF,h0,hu,hb⟩ := all_finite hp ht M hd
  refine ⟨F,hF,h0,hu,fun c hc he => ?_⟩
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hc i))
  rw [← Finset.sum_mul,he,one_mul] at hl
  exact hl

open MeasureTheory in
theorem span_lottery [MeasurableSpace ι] (hp : 0<p) (ht : p<1)
    (h : ∀ i, Spans (M i)) (hd : n+2 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Coin.ConvexPL p F ∧ F.f 0=1 ∧ (∃! x,F.f x=0) ∧
      ∀ (μ : Measure ι) [IsProbabilityMeasure μ],
      Integrable (fun i => F.f (query F (M i) (n+1))) μ →
        floorRate p n ≤ ∫ i, F.f (query F (M i) (n+1)) ∂μ := by
  obtain ⟨F,hF,h0,hu,hb⟩ := all_span hp ht h hd
  refine ⟨F,hF,h0,hu,fun μ _ hi => ?_⟩
  have hl := integral_mono (integrable_const (floorRate p n)) hi hb
  rwa [integral_const,probReal_univ,one_smul] at hl

end Oracle.Ill.Batch
end PL01.Family
