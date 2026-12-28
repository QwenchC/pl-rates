import Papers.FirstVariation
import Papers.RegularLimits
/-! Rigidity of all maximizing critical trajectories, in the original coordinates. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {κ : Param} {F : Smooth E} {x y v : E} {H : E →L[ℝ] E} {p h ℓ z r d : ℝ}

theorem peak_chain (hz : 0 < z) (pl : PL F κ.p) (hl : Strong F κ.lower)
    (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x) {N : ℕ}
    (hit : F.f ((step F (1+critical κ z))^[N] x) = (rho κ z^2)^N*F.f x)
    (i : ℕ) (hi : i < N) :
    Peak κ z F ((step F (1+critical κ z))^[i] x) ((step F (1+critical κ z))^[i+1] x) := by
  let T := step F (1+critical κ z)
  have hr := sq_pos_of_pos (rho_pos κ z)
  have he (j : ℕ) (hj : j ≤ N) : F.f (T^[j] x)=(rho κ z^2)^j*F.f x := by
    have hb := (canonical κ hz.le).exact_rate.upper F pl hl hn
    apply le_antisymm (hb x j)
    have hu := hb (T^[j] x) (N-j)
    change F.f (T^[N-j] (T^[j] x)) ≤ _ at hu
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj] at hu
    change F.f (T^[N] x)=_ at hit
    rw [hit] at hu
    apply le_of_mul_le_mul_left _ (pow_pos hr (N-j))
    rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  exact ⟨hz,pl,hl,hn,(he i hi.le).symm ▸ mul_pos (pow_pos hr i) hx,
    Function.iterate_succ_apply' _ _ _,by
      change F.f (T^[i+1] x)=_ * F.f (T^[i] x)
      rw [he _ hi,he _ hi.le,pow_succ',mul_assoc]⟩

theorem on_plane (hz : 0 < z) (pl : PL F κ.p) (hl : Strong F κ.lower)
    (hn : ∀ u, 0 ≤ F.f u) (hx : 0 < F.f x) {N : ℕ}
    (hit : F.f ((step F (1+critical κ z))^[N] x) = (rho κ z^2)^N*F.f x) :
    ∃ L : Submodule ℝ E, FiniteDimensional ℝ L ∧ Module.finrank ℝ L ≤ 2 ∧
      ∀ i ≤ N, (step F (1+critical κ z))^[i] x - x ∈ L ∧
        F.g ((step F (1+critical κ z))^[i] x) ∈ L := by
  classical
  let T := step F (1+critical κ z)
  let P := fun i : ℕ => T^[i] x
  let S : Set E := {F.g (P 0),F.g (P 1)}
  let L := Submodule.span ℝ S
  have hS : S.Finite := Set.finite_insert.mpr (finite_singleton _)
  have hg (i : ℕ) : i ≤ N → F.g (P i) ∈ L := by
    induction i using Nat.twoStepInduction with
    | zero => exact fun _ => Submodule.subset_span (by simp [S])
    | one => exact fun _ => Submodule.subset_span (by simp [S])
    | more i h _ =>
      intro hi
      have A := peak_chain hz pl hl hn hx hit i (by omega)
      have B := peak_chain hz pl hl hn hx hit (i+1) (by omega)
      have he : F.g (P (i+2))=rho κ z^2 • F.g (P i) := A.rigidity B
      rw [he]
      exact L.smul_mem _ (h (by omega))
  refine ⟨L,Module.Finite.span_of_finite _ hS,?_,fun i hi => ⟨?_,hg i hi⟩⟩
  · let _ := hS.fintype
    refine (finrank_span_le_card S).trans ?_
    have hm : S.toFinset = {F.g (P 0),F.g (P 1)} := by ext y;simp [S]
    rw [hm]
    exact Finset.card_le_two
  · change P i-x ∈ L
    induction i with
    | zero => simp [P]
    | succ i ih =>
      have he : P (i+1)-x=(P i-x)-(1+critical κ z) • F.g (P i) := by
        rw [show P (i+1)=T (P i) from Function.iterate_succ_apply' _ _ _]
        unfold T step
        abel
      rw [he]
      exact L.sub_mem (ih (by omega)) (L.smul_mem _ (hg _ (by omega)))

end PL01.Family
