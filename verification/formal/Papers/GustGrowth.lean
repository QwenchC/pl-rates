import Papers.GustSize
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

/-- VI §4 (growth). All five projected errors are second order. The same
constant works over the whole bounded bend interval or the indicated family
of ordinary indices. The index filter may also vary the positions. -/
theorem asymptotics {ι : Type*} {L : Filter ι} {M : ℝ}
    (D : ι → Ref E) (t ε χ : ι → ℝ) (j f R : ι → E)
    (ref : ∀ᶠ i in L, Control (D i) M ∧ ‖(D i).A‖≤M ∧ (D i).r=√(χ i) ∧ 0≤χ i)
    (obs : ∀ᶠ i in L, Position (D i) M (t i) (j i) ∧ ε i≤χ i ∧
      ‖f i‖≤ε i*‖negGrad (D i).F (t i • ((D i).y+j i))‖ ∧ Supporting (D i) (t i) (j i) (f i) (R i)) :
    let P := fun i => perturb (D i) (t i) (j i)
    let Q := fun i => R i-(D i).C
    P =O[L] (fun i => √(χ i)) ∧ Q =O[L] (fun i => √(χ i)) ∧
    (fun i => ⟪(D i).mid,P i⟫) =O[L] χ ∧ (fun i => ⟪(D i).C,P i⟫) =O[L] χ ∧
    (fun i => ⟪(D i).A,Q i⟫) =O[L] χ ∧ (fun i => ⟪(D i).B,Q i⟫) =O[L] χ ∧
    (fun i => ⟪(D i).C,Q i⟫) =O[L] χ := by
  have hv : ∀ᶠ i in L,
      Estimates (D i) (perturb (D i) (t i) (j i)) (R i-(D i).C) (constant M) := by
    filter_upwards [ref,obs] with i h e
    exact size h.1 h.2.1 e.1 (by rw [h.2.2.1,sq_sqrt h.2.2.2];exact e.2.1) e.2.2.1 e.2.2.2
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> apply IsBigO.of_bound (constant M) <;>
    filter_upwards [ref,hv] with i h e <;>
    simp only [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg h.2.2.2]
  · simpa only [h.2.2.1] using e.rP
  · simpa only [h.2.2.1] using e.rQ
  · simpa only [h.2.2.1,sq_sqrt h.2.2.2] using e.dp
  · simpa only [h.2.2.1,sq_sqrt h.2.2.2] using e.cp
  · simpa only [h.2.2.1,sq_sqrt h.2.2.2] using e.aq
  · simpa only [h.2.2.1,sq_sqrt h.2.2.2] using e.bq
  simpa only [h.2.2.1,sq_sqrt h.2.2.2] using e.cq

end PL01.Family.Coin.Noise.Growth
