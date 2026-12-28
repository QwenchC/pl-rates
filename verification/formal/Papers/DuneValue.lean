import Papers.WashSharp
import Papers.BoundedGame
import Papers.QuadraticData
import Papers.GustResult
import Family.Closed
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}

/-- Two adaptive calls, exact function values and a measurable gradient oracle
with relative error and private memory. The dimension is chosen before play. -/
def V (p ε : ℝ) := sSup (Set.range fun d : ℕ => WN d 2 p 0 ε)

lemma in_dimension (d : ℕ) (p ε : ℝ) : WN d 2 p 0 ε≤V p ε := by
  refine le_csSup ⟨1,?_⟩ (Set.mem_range_self d)
  rintro _ ⟨d,rfl⟩
  exact at_most_one _ _ _ _ _

lemma value_le (h : ∀ d : ℕ, WN d 2 p 0 ε≤ t) : V p ε≤ t :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨d,rfl⟩;exact h d)

lemma Vle (p ε : ℝ) : V p ε≤1 := value_le fun _ => at_most_one _ _ _ _ _
lemma Vnn (p ε : ℝ) : 0≤V p ε :=
  (Many.nonneg 0 2 p 0 ε).trans (in_dimension _ _ _)

lemma mono (p : ℝ) (h : ε≤η) : V p ε≤V p η := by
  apply value_le
  intro d
  refine le_trans ?_ (in_dimension d p η)
  apply below
  rintro t ⟨ht,Ω,m,μ,T,hμ,hT⟩
  refine Many.min_le ⟨ht,Ω,m,μ,T,hμ,?_⟩
  intro F hF h₀ B b R hR z
  exact hT F hF h₀ B b R ⟨hR.1,fun u x => (hR.2 u x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩ z
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Smooth E}

open Trails.Arc.Shield

lemma forget (hp : 0<p) (he : 0≤ε) (h : t∈bounds E 2 p 0 ε) : t∈allRisks E p := by
  obtain ⟨ht,Ω,m,μ,T,hμ,hT⟩ := h
  cases T with
  | query q₀ hq₀ T =>
  cases T with
  | query q₁ hq₁ T =>
  cases T with
  | finish o ho =>
  let U : Ω → Rule E := fun a => ⟨q₀ a,fun x => q₁ (a,x),fun z => o ((a,z.1),z.2)⟩
  refine ⟨ht,Ω,m,μ,U,hμ,⟨hq₀,hq₁,ho.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk
    measurable_snd.snd)⟩,?_⟩
  intro F hF h₀
  have hn : ∀ x,0≤F.f x := fun x => hF.2.2.1 (mem_range_self x)
  obtain ⟨z,hz,_⟩ := Quadratic.growth hp hF.2.1 hF.1 hn 0
  let R : Unit × E → E × Unit := fun z => (F.g z.2,())
  have hl : legal F ε R := by
    refine ⟨(F.cont.measurable.comp measurable_snd).prodMk measurable_const,?_⟩
    intro _ x
    simpa [R] using mul_nonneg he (norm_nonneg (F.g x))
  exact hT F ⟨hF.2.1,hF.1,hn,z,hz⟩ h₀ Unit inferInstance R hl ()

lemma exact_lower (hp : 0<p) (he : 0≤ε) : Trails.Arc.Shield.full p≤V p ε := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  refine le_trans ?_ (in_dimension d p ε)
  apply below
  exact fun _ h => csInf_le ⟨0,fun _ e => e.1⟩ (forget hp he h)

end PL01.Family.Coin.Noise.OracleGame
