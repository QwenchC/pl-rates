import Papers.QuartzFull
open Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery
open Oracle Interp
set_option maxHeartbeats 1800000
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p H k Q : ℝ}

omit [CompleteSpace E] in
lemma outside (h : ¬FiniteDimensional ℝ E) (S : Set E) (hs : S.Finite) :
    ∃ e : E,‖e‖=1 ∧ ∀ x∈S,⟪e,x⟫=0 := by
  let W := Submodule.span ℝ S
  have : FiniteDimensional ℝ W := Module.Finite.span_of_finite _ hs
  have ht : W≠⊤ := by
    intro he
    apply h
    apply FiniteDimensional.of_surjective W.subtype
    intro x
    exact ⟨⟨x,by rw [he];trivial⟩,rfl⟩
  have hn : Wᗮ≠⊥ := fun he => ht (orthogonal_eq_bot_iff.mp he)
  obtain ⟨v,hv,h₀⟩ := exists_mem_ne_zero_of_ne_bot hn
  have hp := norm_pos_iff.mpr h₀
  refine ⟨‖v‖⁻¹ • v,?_,fun x hx => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  exact (W.mem_orthogonal' _).mp (Wᗮ.smul_mem _ hv) x (subset_span hx)

end PL01.Family.TwoQuery
