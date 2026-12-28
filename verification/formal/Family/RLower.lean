import Family.RSheet
/-! Resisting two arbitrary adaptive evaluations by revealing three orthogonal axes. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle

open Submodule Module

variable [FiniteDimensional ℝ E]
variable {a δ H : ℝ}

omit [CompleteSpace E] in
lemma axis (W : Submodule ℝ E) (h : finrank ℝ W < finrank ℝ E) {D : ℝ}
    (hd : 0 < D) :
    ∃ A : E, ⟪A,A⟫=D ∧ ∀ x ∈ W, ⟪x,A⟫=0 := by
  obtain ⟨e,he,hv⟩ := fresh W h
  refine ⟨√D • e,?_,?_⟩
  · rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,
      mul_one,←sq,sq_sqrt hd.le]
  intro x hx
  rw [real_inner_comm,real_inner_smul_left,hv _ hx,mul_zero]

/-- All deterministic two-query methods, including non-span queries and outputs.
Only the first point costs an optional sixth dimension. -/
theorem deterministic (M : Alg E) (t : Small a δ) (hs : H*δ^2=1)
    (hd : finrank ℝ (ℝ ∙ M []) + 5 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=H ∧ H-loss a δ ≤ F.f (query F M 2) := by
  let X := M []
  have hw : 0 < width a δ := by linarith only [t.sizes.1]
  have hr : finrank ℝ (ℝ ∙ X) + 5 ≤ finrank ℝ E := hd
  have hx : X ∈ (ℝ ∙ X) := mem_span_singleton_self _
  obtain ⟨A,hA,ha⟩ := axis (ℝ ∙ X) (by omega) hw
  obtain ⟨U,hu,huA,hrU⟩ := enlarge (ℝ ∙ X) A
  let u := value H (first a δ) X A
  let Y := M [u]
  let h := ⟪Y,A⟫/width a δ
  let q := t.plan h
  obtain ⟨V,hv,hvY,hrV⟩ := enlarge U Y
  obtain ⟨B,hB,hb⟩ := axis V (by omega) q.dim
  obtain ⟨W,hwV,hwB,hrW⟩ := enlarge V B
  let v := value H (first a δ+q.r) Y (q.M A B 0)
  let x := M [u,v]
  obtain ⟨T,ht,htx,hrT⟩ := enlarge W x
  obtain ⟨C,hC,hc⟩ := axis T (by omega) hw
  have f : Frame a δ q.D h A B C X Y :=
    ⟨hA,hB,hC,hb _ (hv huA),hc _ (ht (hwV (hv huA))),hc _ (ht hwB),
      ha _ hx,hb _ (hv (hu hx)),hc _ (ht (hwV (hv (hu hx)))),
      (div_mul_cancel₀ _ hw.ne').symm,hb _ hvY,hc _ (ht (hwV hvY))⟩
  have hp : ⟪C,x⟫=0 := by rw [real_inner_comm,hc _ htx]
  obtain ⟨F,hF,h0,h1,h2,h3⟩ := (q.reply t f).realize t hs hp
  have eq : q.M A B C=q.M A B 0 := by simp [Sheet.M,tri]
  rw [eq] at h2
  have hQ : query F M 2=x := by
    change M [response F X,response F (M [response F X])]=x
    rw [h1]
    change M [u,response F Y]=x
    rw [h2]
  exact ⟨F,hF,h0,by rw [hQ];exact h3⟩

theorem dimension_six (M : Alg E) (t : Small a δ) (hs : H*δ^2=1)
    (hd : 6 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=H ∧ H-loss a δ ≤ F.f (query F M 2) :=
  deterministic M t hs (by have := one_dim (M []);omega)
