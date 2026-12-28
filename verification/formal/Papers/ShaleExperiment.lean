import Papers.ShaleRot
import Papers.ShaleFee
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}

structure Room (ε δ ν : ℝ) : Prop where
  e : 0≤ε
  n : 0<ν
  cut : ν≤1/8
  small : ε+(2+ε)*8*ν≤δ
lemma Room.delta (h : Room ε δ ν) : 0≤δ := by
  have := h.e
  have := h.n
  exact le_trans (by positivity) h.small
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

namespace Design
variable (D : Design E p ε r) {T S : Rot E}

omit [FiniteDimensional ℝ E] in
include D in
lemma low : r≤1 := by
  have h := (D.rule 0).2
  simpa only [D.h.unit] using h _ (Submodule.zero_mem _)

lemma at_first (h : Room ε δ ν) (hx : narrow D.emb ν x) :
    D.respond δ false x=x-D.emb D.A := by
  have e : ‖D.move false x-D.full.g x‖≤δ*‖D.full.g x‖ :=
    head_read D.h h.e h.n.le h.cut h.small hx
  rw [respond,ite_eq_left e]
  rfl
lemma at_next (h : Room ε δ ν) (hx : narrow D.emb ν x)
    (hy : narrow D.emb ν ((lock (D.emb D.A) x).starProjection y)) :
    D.respond δ true y=y-D.emb (D.U (D.axial y)) := by
  have e : ‖D.move true y-D.full.g y‖≤δ*‖D.full.g y‖ :=
    lifted_read h.e h.n.le h.small (D.rule _).1.le (second_thin hx hy h.n.le h.cut)
  rw [respond,ite_eq_left e]
  rfl
variable [MeasurableSpace E] [BorelSpace E]
  {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω}

def cost (δ : ℝ) (P : Tree E Ω n) (a : Ω) (b : Bool) (T : Rot E) :=
  risk (D.rotated T) (D.strategy δ T) P a b

lemma cost_meas (δ : ℝ) (P : Tree E Ω n) {U : Λ → Rot E} {Z : Λ → Ω} {q : Λ → Bool}
    (hu : Measurable U) (hz : Measurable Z) (hq : Measurable q) :
    Measurable (fun i => D.cost δ P (Z i) (q i) (U i)) := by
  have h (x : Λ → E) (hx : Measurable x) :
      Measurable (fun i => (D.rotated (U i)).f (x i)) := by
    simp only [D.rotated_f]
    exact D.full.cont_f.measurable.comp (meas_act hu hx)
  exact ENNReal.measurable_ofReal.comp (h _ (Many.play_meas (R:=fun i => D.strategy δ (U i))
    h (fun _ hx _ hb => D.play_meas δ hu hb hx) P hz hq))

lemma measured (δ : ℝ) (P : Tree E Ω n) (a : Ω) (b : Bool) :
    Measurable (D.cost δ P a b) :=
  D.cost_meas δ P measurable_id measurable_const measurable_const

omit [BorelSpace E] in
lemma record (P : Tree E (Ω × ℝ × E) n) (q : Ω → E) (hq : Measurable q) (a : Ω) (b : Bool)
    (hx : act T (q a)=x) (hj : x∈Kᗮ) (hy : D.respond δ b x ∈ Kᗮ) (L : free K) :
    D.cost δ (.query q hq P) a b ((L:Rot E)*T)=
      D.cost δ P (a,D.full.f x,(act T).symm (D.respond δ b x)) true ((L:Rot E)*T) := by
  have h₁ : act ((L:Rot E)*T) (q a)=x := by rw [act_mul,hx,free_fixed L hj]
  have h₂ : (act ((L:Rot E)*T)).symm (D.respond δ b x)=(act T).symm (D.respond δ b x) := by
    apply (act ((L:Rot E)*T)).symm_apply_eq.mpr
    rw [act_mul,LinearIsometryEquiv.apply_symm_apply,free_fixed L hy]
  have h₃ := D.rotated_f ((L:Rot E)*T) (q a)
  rw [h₁] at h₃
  simp only [cost,risk,Many.play,strategy,h₃,h₁,h₂]
end Design

end PL01.Family.Coin.Noise.OracleGame.Hidden
