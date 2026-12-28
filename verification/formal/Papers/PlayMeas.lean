import Papers.Adaptive
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}


omit [BorelSpace E] in
lemma play_meas {g : C → Smooth E} {R : C → B × E → E × B}
    (hg : ∀ q : C → E, Measurable q → Measurable (fun c => (g c).f (q c)))
    (hR : ∀ q : C → E, Measurable q → ∀ b : C → B, Measurable b →
      Measurable (fun c => R c (b c,q c)))
    (P : Tree E A n) {a : C → A} {b : C → B} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun c => play (g c) (R c) P (a c) (b c)) := by
  induction P generalizing b with
  | finish f hf => exact hf.comp ha
  | query q hq P ih =>
    have h₁ : Measurable (fun c => q (a c)) := hq.comp ha
    have h₂ := hR _ h₁ _ hb
    exact ih (ha.prodMk ((hg _ h₁).prodMk h₂.fst)) h₂.snd

lemma risk_meas (F : Smooth E) {R : B × E → E × B} (hR : Measurable R)
    (P : Tree E A n) (b : B) : Measurable (fun a => risk F R P a b) := by
  apply ENNReal.measurable_ofReal.comp
  apply F.cont_f.measurable.comp
  exact play_meas (g:=fun _ => F) (R:=fun _ => R)
    (fun _ h => F.cont_f.measurable.comp h) (fun _ h _ k => hR.comp (k.prodMk h))
    P measurable_id measurable_const

def waitQuery (E : Type) [Zero E] [MeasurableSpace E] :
    (n : ℕ) → {A : Type} → [MeasurableSpace A] → Tree E A n
  | 0,_,_ => .finish (fun _ => 0) measurable_const
  | n+1,_,_ => .query (fun _ => 0) measurable_const (waitQuery E n)

omit [BorelSpace E] in
lemma wait_play (F : Smooth E) (R : B × E → E × B) (a : A) (b : B) (n : ℕ) :
    play F R (waitQuery E n) a b=0 := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    rw [waitQuery,play]
    exact ih _ _ _

end PL01.Family.Relative.OneQuery.Haar.Many
