import Papers.GustScenario
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

/-! VI §4 (growth), from the common-function setting. In the ordinary case
t=(1+i)⁻¹ and j=0. In the bend case t=1 and j=−η v a A'. -/

def admissible (D : Ref E) (t : ℝ) (j f : E) (ε : ℝ) :=
  ‖f‖≤ε*‖negGrad D.F (t • (D.y+j))‖ ∧ ∀ y∈outputs D t j f,D.h≤D.F.f y

theorem Scenario.uniform {F : Smooth E} {errA : E}
    (H : Scenario F η ε h errA f) :
    ∃ C : E,let D := reference F η ε h errA f C
            Shared D ∧ ∀ (N t : ℝ) (j g : E), Position D N t j → admissible D t j g ε →
              ∃ Q,Supporting D t j g (D.C+Q) ∧
              Estimates D (perturb D t j) Q (constant (max N referenceCost)) := by
  obtain ⟨C,G⟩ := H.shared
  have hs : ε≤(√(η^2+ε))^2 := by
    have := H.nn
    rw [sq_sqrt (by positivity)]
    linarith only [sq_nonneg η]
  refine ⟨C,G,?_⟩
  intro N t j g pos obs
  obtain ⟨G₁,G₂⟩ := G.bounded N
  exact growth G₁ G₂ (pos.mono (le_max_left N _)) hs obs.1 obs.2

theorem shared_growth {ι : Type*} {L : Filter ι} {M : ℝ}
    (D : ι → Ref E) (t ε χ : ι → ℝ) (j f R : ι → E)
    (ref : ∀ᶠ i in L, Shared (D i) ∧ (D i).r=√(χ i) ∧ 0≤χ i)
    (obs : ∀ᶠ i in L, Position (D i) M (t i) (j i) ∧ ε i≤χ i ∧
      ‖f i‖≤ε i*‖negGrad (D i).F (t i • ((D i).y+j i))‖ ∧ Supporting (D i) (t i) (j i) (f i) (R i)) :
    let P := fun i => perturb (D i) (t i) (j i)
    let Q := fun i => R i-(D i).C
    P =O[L] (fun i => √(χ i)) ∧ Q =O[L] (fun i => √(χ i)) ∧
    (fun i => ⟪(D i).mid,P i⟫) =O[L] χ ∧ (fun i => ⟪(D i).C,P i⟫) =O[L] χ ∧
    (fun i => ⟪(D i).A,Q i⟫) =O[L] χ ∧ (fun i => ⟪(D i).B,Q i⟫) =O[L] χ ∧
    (fun i => ⟪(D i).C,Q i⟫) =O[L] χ := by
  apply asymptotics (M:=max M referenceCost) D t ε χ j f R
  · filter_upwards [ref] with i he
    exact ⟨(he.1.bounded M).1,(he.1.bounded M).2,he.2⟩
  filter_upwards [obs] with i he
  exact ⟨he.1.mono (le_max_left M _),he.2⟩

end PL01.Family.Coin.Noise.Growth
