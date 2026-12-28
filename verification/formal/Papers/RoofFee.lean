import Papers.RoofOften
import Papers.RoofMeas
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

lemma allowance_le (ν : ℝ) (hd : d ≤ k) : allowance ν k ≤ allowance ν d := by
  unfold allowance
  gcongr

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

lemma fee_bound (he : e ∈ P) (he' : ‖e‖=1) (hd : d+2 ≤ finrank ℝ P) (hn : 0 < ν)
    {X : Rot E → E} (hx : Measurable X)
    (ht : ∀ (T : Rot E) (L : free P), X ((L:Rot E)*T)=act (L:Rot E) (X T)) :
    Often ν d 1 (fun T => Tiny ν e (P.starProjection (X T))) := by
  let g := fun T => fee ν e (P.starProjection (X T))
  have hg : Measurable g := by
    have hv := ray_meas.comp (P.starProjection.continuous.measurable.comp hx)
    exact measurable_const.mul (meas_square.comp (measurable_const.inner hv))
  refine ⟨g,hg,?_,?_⟩
  · obtain ⟨k,hk⟩ : ∃ k, d≤k ∧ finrank ℝ P=k+2 := ⟨finrank ℝ P-2,by omega⟩
    have hb (T : Rot E) :
        (∫⁻ L : free P, g ((L:Rot E)*T) ∂law (free P)) ≤ allowance ν d := by
      simp only [g,ht,comm_proj]
      exact (fee_free ν he (proj_mem _ _) hk.2).trans (allowance_le ν hk.1)
    have hm : Measurable (Function.uncurry (fun T : Rot E =>
        fun L : free P => g ((L:Rot E)*T))) :=
      hg.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
    have hh := lintegral_mono (μ:=Relative.OneQuery.Haar.avg E) hb
    rw [lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap hm.aemeasurable] at hh
    simpa only [lintegral_mul_left_eq_self,lintegral_const,measure_univ,mul_one,Nat.cast_one,one_mul]
      using hh
  intro T h
  by_contra h'
  exact (not_lt_of_ge ((show (1:ℝ≥0∞) ≤ 2 by norm_num).trans
    (fee_large hn (by linarith : ‖e‖ ≤ 3) h'))) h

end PL01.Family.Oracle.Ill.Roof
