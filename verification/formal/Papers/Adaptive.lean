import Papers.PlanarCost
/-! Public-history oracle and adaptive measured policies. The entire private seed
can be retained as part of the state. Oracle memory does not contain the seed. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

inductive Tree (E : Type) [MeasurableSpace E] : (A : Type) → [MeasurableSpace A] → ℕ → Type 1 where
  | finish {A : Type} [MeasurableSpace A] (f : A → E) (hf : Measurable f) : Tree E A 0
  | query {A : Type} [MeasurableSpace A] {n : ℕ} (q : A → E) (hq : Measurable q)
      (next : Tree E (A × ℝ × E) n) : Tree E A (n+1)

variable {F : Smooth E}

def legal (F : Smooth E) (e : ℝ) (R : B × E → E × B) : Prop :=
  Measurable R ∧ ∀ (b : B) (x : E), ‖(R (b,x)).1-F.g x‖ ≤ e*‖F.g x‖

def play (F : Smooth E) (R : B × E → E × B) :
    {A : Type} → [MeasurableSpace A] → {n : ℕ} → Tree E A n → A → B → E
  | _A,_m,_,@Tree.finish _ _ _ _ f _,a,_ => f a
  | _A,_m,_,@Tree.query _ _ _ _ _ q _ P,a,b =>
    play F R P (a,F.f (q a),(R (b,q a)).1) (R (b,q a)).2

def risk (F : Smooth E) (R : B × E → E × B) (P : Tree E A n) (a : A) (b : B) :=
  ENNReal.ofReal (F.f (play F R P a b))

def certificate (μ : Measure A) (P : Tree E A n) (p ℓ e r : ℝ) : Prop :=
  ∀ (F : Smooth E), Admissible F p ℓ → F.f 0=1 →
    ∀ (B : Type) (_ : MeasurableSpace B) (R : B × E → E × B), legal F e R →
    ∀ b, (∫⁻ a, risk F R P a b ∂μ) ≤ ENNReal.ofReal r

def bounds (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (n : ℕ) (p ℓ e : ℝ) : Set ℝ :=
  {r | 0≤r ∧ ∃ (A : Type) (_ : MeasurableSpace A) (μ : Measure A) (P : Tree E A n),
    IsProbabilityMeasure μ ∧ certificate μ P p ℓ e r}

def minimax (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (n : ℕ) (p ℓ e : ℝ) := sInf (bounds E n p ℓ e)

def WN (d n : ℕ) (p ℓ e : ℝ) := minimax (Space d) n p ℓ e

omit [BorelSpace E] in
lemma commutes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (p ℓ e : ℝ) : bounds E 1 p ℓ e=risks E p ℓ e := by
  ext r
  constructor
  · rintro ⟨hr,A,m,μ,P,hμ,hP⟩
    cases P with
    | query q hq Y =>
      cases Y with
      | finish f hf =>
        refine ⟨hr,A,m,μ,q,fun a z v => f (a,z,v),hμ,hq,hf,fun F V hv => ?_⟩
        have h : legal F e (fun z : Unit × E => (V z.2,())) :=
          ⟨(hv.2.2.1.comp measurable_snd).prodMk measurable_const,fun _ => hv.2.2.2⟩
        exact hP F hv.1 hv.2.1 _ _ _ h ()
  rintro ⟨hr,A,m,μ,q,f,hμ,hq,hf,h⟩
  let P := Tree.query q hq (.finish (fun z => f z.1 z.2.1 z.2.2) hf)
  refine ⟨hr,A,m,μ,P,hμ,fun F ha h0 B m R hR b => ?_⟩
  exact h F (fun x => (R (b,x)).1)
    ⟨ha,h0,(hR.1.comp (measurable_const.prodMk measurable_id)).fst,hR.2 b⟩

lemma first (d : ℕ) (p ℓ e : ℝ) : WN d 1 p ℓ e=W d p ℓ e := by
  unfold WN minimax W value
  rw [commutes]

end PL01.Family.Relative.OneQuery.Haar.Many
