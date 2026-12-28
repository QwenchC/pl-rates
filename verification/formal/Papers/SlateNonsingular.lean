import Papers.SlateFixed
open Filter Set Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E} {u v : E}
variable {z t : ℂ} {R : ℝ}

namespace Shrink
variable [CompleteSpace E] [FiniteDimensional ℂ E]
  {B : E →ₗ[ℂ] E} {G : E → E}
  (H : Shrink f) (he : ∀ u, f u=u-B (G u))
include H he
omit [FiniteDimensional ℂ E] in
lemma onto : Function.Surjective B := by
  intro v
  let c := 1/(4*(1+‖v‖))
  have hc : 0<c := by unfold c;positivity
  have h : ‖(c:ℂ) • v‖≤1/4 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    unfold c
    field_simp
    linarith
  obtain ⟨x,_,hx⟩ := H.shifted h
  rw [he] at hx
  have hy : B (G x)=(c:ℂ) • v := by
    rw [sub_add_eq_add_sub,sub_eq_iff_eq_add] at hx
    exact (add_left_cancel hx).symm
  refine ⟨(c:ℂ)⁻¹ • G x,?_⟩
  rw [map_smul,hy,inv_smul_smul₀ (by exact_mod_cast hc.ne')]
lemma nonsingular : Function.Injective B :=
  LinearMap.injective_iff_surjective.mpr (H.onto he)
lemma root : G (solve f)=0 := by
  apply H.nonsingular he
  have h := H.solved.2
  rw [he,sub_eq_self] at h
  rw [map_zero,h]
omit [FiniteDimensional ℂ E] in
lemma only (hu : ‖u‖≤1) (h : G u=0) : u=solve f :=
  H.unique hu (H.solved.1.trans (by norm_num)) (by rw [he,h,map_zero,sub_zero]) H.solved.2
end Shrink

end PL01.Family.TwoQuery.Slate
