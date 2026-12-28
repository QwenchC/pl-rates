import Papers.Drift
import Papers.Splice
/-! A local variational inequality valid for every secant, including jumps. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open BoundedContinuousFunction
open scoped Classical
namespace Dual
variable (D : Dual P δ X L)

include D in
lemma allowance (hk : ∀ i, ∀ q ∈ Icc 0 P.T, ‖P.normal i (X q)‖ ≤ b)
    (hs : s ∈ Icc (0:ℝ) P.T) (ht : t ∈ Icc (0:ℝ) P.T) (hst : s ≤ t)
    (hv : ‖z‖ ≤ 1) (j : Tick ι P.T) :
    P.lin X δ j (patch X s t z) ≤ (tail P X s ((t-s) • z-(X t-X s)) +
      rangeWeight (T:=P.T) s t (fun _ : ι => b*(2*(t-s))) : Readout ι P.T) j := by
  have h := D.best.pilot
  have h' := h.splice hs ht hst hv
  rw [BoundedContinuousFunction.add_apply,tail_apply h,range_apply hst,Arena.lin]
  apply (add_le_of_nonpos_left (sub_nonpos.mpr (D.best.clears _ _ j.atTime))).trans
  by_cases hh : s ≤ j.pt
  · rw [ite_eq_left hh]
    by_cases hj : j.pt < t
    · rw [ite_eq_left (And.intro hh hj)]
      apply sub_le_iff_le_add'.mp
      rw [← inner_sub_right,← patch_late X hst z (le_rfl : t ≤ t),
        sub_sub_sub_comm]
      apply (real_inner_le_norm _ _).trans
      have he := h'.short ht j.atTime
      have he' := h.short ht j.atTime
      rw [abs_of_neg (sub_neg.mpr hj)] at he he'
      apply mul_le_mul (hk j.lab _ j.atTime) _ (norm_nonneg _) ((norm_nonneg _).trans (hk j.lab _ j.atTime))
      apply (norm_sub_le _ _).trans
      linarith
    rw [patch_late _ hst z (le_of_not_gt hj),ite_eq_right (by tauto : ¬(s ≤ j.pt ∧ j.pt<t)),add_zero]
  rw [patch_early _ hst z (le_of_not_ge hh),ite_eq_right hh,ite_eq_right (by tauto :
    ¬(s ≤ j.pt ∧ j.pt<t)),sub_self,inner_zero_right,add_zero]

variable [FiniteDimensional ℝ E]
lemma policy (hk : ∀ i, ∀ q ∈ Icc 0 P.T, ‖P.normal i (X q)‖ ≤ b)
    (hs : s ∈ Icc (0:ℝ) P.T) (ht : t ∈ Icc (0:ℝ) P.T) (hst : s ≤ t)
    (hv : ‖z‖ ≤ 1) :
    (t-s)*(⟪D.shaft s,z⟫-‖z‖) ≤
      ⟪D.shaft s,X t-X s⟫-‖X t-X s‖+
      b*(2*(t-s))*((∑ i,D.mass t i)-(∑ i,D.mass s i)) := by
  let u := (t-s) • z-(X t-X s)
  let w := rangeWeight (T:=P.T) s t (fun _ : ι => b*(2*(t-s)))
  have h := D.supports _ _ (D.best.pilot.splice hs ht hst hv) _ (D.allowance hk hs ht hst hv)
  rw [← D.best.hit,patch_late _ hst _ ht.2,bill_late _ hst _ ht.2] at h
  change D.F (u,tail P X s u+w) ≤ _ at h
  rw [show (u,tail P X s u+w)=(u,tail P X s u)+((0:E),w) by simp,map_add,← D.shaft_eq] at h
  have h' : -D.F (0,w)=b*(2*(t-s))*((∑ i,D.mass t i)-(∑ i,D.mass s i)) := by
    change D.μ w=_
    rw [show w=rangeWeight s t (fun _ : ι => b*(2*(t-s))) by rfl,D.range_value,
      ← Finset.mul_sum,Finset.sum_sub_distrib]
  unfold u at h
  rw [inner_sub_right,real_inner_smul_right] at h
  linarith only [h,h',(D.best.pilot.steps _ hs _ ht hst).1]

end Dual

end PL01.Family.Interp.Billiard
