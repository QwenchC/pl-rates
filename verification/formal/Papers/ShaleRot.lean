import Papers.ShaleError
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

structure Source (p ε r : ℝ) where
  F : Smooth Base
  A : Base
  h : Guard F A p ε r
  U : ℝ → Base
  meas : Measurable U
  rule : ∀ s,allowed F A s (U s) ε ∧ protects F A (U s) r

structure Design (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε r : ℝ) extends Source p ε r where
  emb : Base →ₗᵢ[ℝ] E

namespace Design
variable (D : Design E p ε r)

def full := Lift.extend D.emb D.F
def axial (x : E) := Trails.Arc.Shield.along D.A (project D.emb x)
def suggest (seen : Bool) (x : E) := if seen then D.U (D.axial x) else D.A
def move (seen : Bool) (x : E) := x-D.emb (D.suggest seen x)
def respond (δ : ℝ) (seen : Bool) (x : E) :=
  if ‖D.move seen x-D.full.g x‖≤δ*‖D.full.g x‖ then D.move seen x else D.full.g x
def rotated (T : Rot E) := View.model D.full 0 one_pos (act T)
def strategy (δ : ℝ) (T : Rot E) (z : Bool × E) :=
  ((act T).symm (D.respond δ z.1 (act T z.2)),true)

lemma rotated_f (T : Rot E) (x : E) : (D.rotated T).f x=D.full.f (act T x) := by
  simp [rotated,View.model,View.point]
lemma rotated_g (T : Rot E) (x : E) : (D.rotated T).g x=(act T).symm (D.full.g (act T x)) := by
  simp [rotated,View.model,View.point]
lemma adm (h : PL01.Family.Valid p 0) (T : Rot E) : Admissible (D.rotated T) p 0 :=
  View.admissible one_pos (act T) (Lift.admissible _ _ h D.h.law) 0
lemma initial (T : Rot E) : (D.rotated T).f 0=1 := by
  simp [rotated_f,full,Lift.value,rest,D.h.unit]
lemma lower (h : PL01.Family.Valid p 0) : Strong D.full 0 := (Lift.admissible D.emb D.F h D.h.law).lower
lemma nn (h : PL01.Family.Valid p 0) : ∀ x,0≤D.full.f x := (Lift.admissible D.emb D.F h D.h.law).nn

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type} [MeasurableSpace Ω] {u : Ω → E} {b₀ : Ω → Bool} {R : Ω → Rot E}

lemma axial_meas : Measurable D.axial :=
  (continuous_const.inner (project D.emb).continuous).measurable.div_const _

lemma move_meas (hb : Measurable b₀) (hu : Measurable u) :
    Measurable (fun i => D.move (b₀ i) (u i)) :=
  hu.sub (D.emb.continuous.measurable.comp (Measurable.ite
    (measurableSet_eq_fun hb (measurable_const (a:=true)))
    (D.meas.comp (D.axial_meas.comp hu)) measurable_const))

lemma resp_meas (δ : ℝ) (hb : Measurable b₀) (hu : Measurable u) :
    Measurable (fun i => D.respond δ (b₀ i) (u i)) := by
  have hm := D.move_meas hb hu
  have hg := D.full.cont.measurable.comp hu
  exact Measurable.ite (measurableSet_le (hm.sub hg).norm (measurable_const.mul hg.norm)) hm hg

lemma play_meas (δ : ℝ) (hR : Measurable R) (hb : Measurable b₀) (hu : Measurable u) :
    Measurable (fun i => D.strategy δ (R i) (b₀ i,u i)) := by
  have hf := meas_act hR.inv (D.resp_meas δ hb (meas_act hR hu))
  simpa only [Pi.inv_apply,act_inv,strategy] using hf.prodMk (measurable_const (a:=true))

lemma permits (hd : 0≤δ) (T : Rot E) : legal (D.rotated T) δ (D.strategy δ T) := by
  refine ⟨D.play_meas δ measurable_const measurable_fst measurable_snd,?_⟩
  intro s x
  simp only [strategy,D.rotated_g,←map_sub,LinearIsometryEquiv.norm_map]
  rw [respond]
  split
  · assumption
  rw [sub_self,norm_zero]
  exact mul_nonneg hd (norm_nonneg _)
end Design

end PL01.Family.Coin.Noise.OracleGame.Hidden
