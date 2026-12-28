import Papers.RoofPlay
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

def hitCost (F : Smooth E) (A₀ : Alg E) (i : ℕ) (T : Rot E) :=
  ENNReal.ofReal (F.f (issued F A₀ i T))

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

def JointAt (U : Ω → Alg E) (N : ℕ) : Prop := ∀ i ≤ N,
  Measurable (fun z : Ω × (Fin i → ℝ × E) => U z.1 (List.ofFn z.2))

def Allowed (A₀ : Alg E) (N : ℕ) : Prop :=
  JointAt (fun _ : Unit => A₀) N

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma JointAt.fix (hu : JointAt U N) (a : Ω) : Allowed (U a) N := by
  intro i hi
  exact (hu i hi).comp (measurable_const.prodMk measurable_snd)

lemma JointAt.ask (hu : JointAt U N) {l : Δ → Ω} (hl : Measurable l)
    {t : Δ → Rot E} (ht : Measurable t) (F : Smooth E) (hi : i ≤ N) :
    Measurable (fun a => query (rotate F (t a)) (U (l a)) i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hr : Measurable (fun a => fun j : Fin i =>
        response (rotate F (t a)) (query (rotate F (t a)) (U (l a)) j)) := by
      apply Measurable.of_eval
      intro j
      simp only [record]
      exact seen_meas F ht (ih j j.isLt (j.isLt.le.trans hi))
    have hq : (fun a => query (rotate F (t a)) (U (l a)) i) =
        (fun a => U (l a) (List.ofFn (fun j : Fin i =>
          response (rotate F (t a)) (query (rotate F (t a)) (U (l a)) j)))) :=
      funext fun _ => history _ _ _
    rw [hq]
    exact (hu i hi).comp (hl.prodMk hr)

lemma Allowed.send (ha : Allowed A₀ N) (F : Smooth E) (hi : i ≤ N) :
    Measurable (issued F A₀ i) :=
  meas_act measurable_id (JointAt.ask ha (measurable_const (a:=())) measurable_id F hi)

lemma JointAt.cost (hu : JointAt U N) (F : Smooth E) :
    Measurable (Function.uncurry fun a T => hitCost F (U a) N T) :=
  ENNReal.measurable_ofReal.comp (F.cont_f.measurable.comp
    (meas_act measurable_snd (hu.ask measurable_fst measurable_snd F le_rfl)))

end PL01.Family.Oracle.Ill.Roof
