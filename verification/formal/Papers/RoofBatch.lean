import Papers.RoofFee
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

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

variable {C : Chamber E ξ R} {D : Chamber E c R}

lemma Chamber.mopt (C : Chamber E ξ R) : Measurable (fun x => (C.opt x).1) := by
  have h : (fun x => (C.opt x).1) = (fun x => x-C.fn.g x) := by
    funext x;rw [C.grad,sub_sub_cancel]
  rw [h]
  exact measurable_id.sub C.fn.cont.measurable

lemma batch (he : e ∈ C.Pᗮ) (he' : ‖e‖=1) (hd : d+2 ≤ finrank ℝ C.Pᗮ)
    (hn : 0 < ν) (ha : Allowed A₀ N) (hk : k ≤ N) :
    Often ν d (k+1) (fun T =>
      (∀ i < k, Tiny ν e (C.Pᗮ.starProjection (C.opt (issued C.fn A₀ i T)).1)) ∧
      Tiny ν e (C.Pᗮ.starProjection (issued C.fn A₀ k T))) := by
  apply Often.both _ (fee_bound he he' hd hn (ha.send C.fn hk) (fun T L => C.orbit _ _ L T))
  apply Often.many (h:=fun i T => Tiny ν e (C.Pᗮ.starProjection (C.opt (issued C.fn A₀ i T)).1))
  intro i hi
  apply fee_bound he he' hd hn (C.mopt.comp (ha.send C.fn (hi.le.trans hk)))
  intro T L
  simp only [Function.comp_apply,C.orbit,C.lift]

end PL01.Family.Oracle.Ill.Roof
