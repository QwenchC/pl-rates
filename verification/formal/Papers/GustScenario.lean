import Papers.GustUniform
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

/-- Shared readings before the two normal vectors are selected. The bound h
is the common lower bound on every tested output span. -/
structure Scenario (F : Smooth E) (η ε h : ℝ) (errA f : E) : Prop where
  pos : 0<η
  nn : 0≤ε
  small : √(η^2+ε)≤1/1000000
  model : Model ((η*√η)^2) F
  initial : (η*√η)^2*F.f 0=1
  ref : F.f 0-h≤K
  readA : ‖errA‖≤ε*‖negGrad F 0‖
  readB : ‖f‖≤ε*‖negGrad F (W • (negGrad F 0+errA))‖
  space : ∀ y∈Submodule.span ℝ ({negGrad F 0+errA,
    negGrad F (W • (negGrad F 0+errA))+f} : Set E),h≤F.f y
  common : ∀ i : ℝ, (i=1+a ∨ (∃ q : ℚ, i=q ∧ i∈Ioo W (W+2))) →
    ∃ g : E, ‖g‖≤ε*‖negGrad F (i • (negGrad F 0+errA))‖ ∧
      ∀ y∈Submodule.span ℝ ({negGrad F 0+errA,
        negGrad F (i • (negGrad F 0+errA))+g} : Set E),h≤F.f y

def reference (F : Smooth E) (η ε h : ℝ) (e f C : E) : Ref E :=
  ⟨F,η*√η,√η,√(η^2+ε),h,e,f,C⟩

variable {F : Smooth E} {errA : E}

lemma Scenario.shared (H : Scenario F η ε h errA f) :
    ∃ C, Shared (reference F η ε h errA f C) := by
  obtain ⟨C,hc,ho⟩ := output_support H.model.1 H.space
  have hp := H.pos
  have he := H.nn
  have hr : 0<√(η^2+ε) := by positivity
  have hs : ε≤√(η^2+ε)^2 := by rw [sq_sqrt (by positivity)];linarith only [sq_nonneg η]
  have ht : η≤√(η^2+ε) := by rw [Real.le_sqrt hp.le (by positivity)];linarith only [he]
  have hw : η*√η*√η≤√(η^2+ε)^2 := by
    rw [mul_assoc,mul_self_sqrt hp.le,sq_sqrt (by positivity)]
    linarith only [he]
  have hl : η*√η≤√η*√(η^2+ε) := by
    rw [mul_comm η];exact mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)
  have hh (i : ℝ) (hi : i=1+a ∨ (∃ q : ℚ, i=q ∧ i∈Ioo W (W+2))) :
      Offered (reference F η ε h errA f C) (i • (negGrad F 0+errA)) := by
    obtain ⟨g,hg,hf⟩ := H.common i hi
    exact ⟨g,hg.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)),hf⟩
  exact ⟨C,⟨⟨hr,H.small⟩,mul_pos hp (sqrt_pos.mpr hp),sqrt_pos.mpr hp,hw,hl,H.model,H.initial,
    H.ref,hc,ho _ (Submodule.subset_span (by simp [reference,Ref.gen,Ref.A])),
    ho _ (Submodule.subset_span (by simp [reference,Ref.gen,Ref.readB,Ref.A,Ref.B,Ref.x])),
    H.readA.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)),
    H.readB.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))⟩,
    hh _ (.inl rfl),fun j hj => hh _ (.inr ⟨j,rfl,hj⟩)⟩

lemma Position.mono (p : Position D N t j) (h : N≤u) : Position D u t j := by
  rcases p with ⟨x,hx,a,b⟩|⟨x,hx,η,hη,a,b⟩
  · exact Or.inl ⟨x,⟨hx.1,hx.2.trans h⟩,a,b⟩
  exact Or.inr ⟨x,⟨(neg_le_neg h).trans hx.1,hx.2.trans h⟩,η,hη,a,b⟩

end PL01.Family.Coin.Noise.Growth
