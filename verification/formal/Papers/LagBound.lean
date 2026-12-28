import Papers.QuadraticSharp
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

theorem lag_bound (H : Valid p ℓ) (hh : 1<h) (he : 0<e) (C : Lag α)
    (hb : weighted p ℓ h α=(h*e)^2) :
    α ≤ h*e/(h-1+h*e) ∧ amplitude p ℓ h e=h*e/α := by
  have ht := mul_pos (zero_lt_one.trans hh) he
  have h1 : α*((h-1)/(1-α)) ≤ h*e := by
    apply le_of_sq_le_sq _ ht.le
    rw [mul_pow,← hb,weighted]
    exact mul_le_mul_of_nonneg_left (iso_lower C H h) (sq_nonneg _)
  rw [← mul_div_assoc,div_le_iff₀ C.gap] at h1
  refine ⟨(le_div_iff₀ (add_pos (sub_pos.mpr hh) ht)).mpr (by linarith only [h1]),?_⟩
  apply (sq_eq_sq₀ (amplitude_nn ..) (div_pos ht C.pos).le).mp
  rw [sq_amplitude H he.le,div_pow,price_eq H he.le C hb,← hb,weighted]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero _ C.pos.ne')).symm

theorem stable (H : Valid p ℓ) (he : 0≤e) :
    amplitude p ℓ h e<1 ↔ e<1 ∧ h∈Ioo 0 (2/(1+e)) := by
  have ha := amplitude_nn p ℓ h e
  have hs := sq_amplitude H he h
  rw [show amplitude p ℓ h e < 1 ↔ factorSq p ℓ h e < 1 by
      constructor <;> intro u <;> nlinarith only [ha,hs,u],
    contracts H he,mem_Ioo,lt_div_iff₀ (by linarith : 0<1+e)]
  tauto

theorem joint_hit (H : Valid p ℓ) (he : 0≤e) (h : ℝ) :
    ∃ (G : Smooth Plane) (V : ℕ → Plane), Admissible G p ℓ ∧ 0<G.f (V 0) ∧
      (∀ i,Step G.g h e (V i) (V (i+1))) ∧
      ∀ i,G.f (V i)/G.f (V 0)=amplitude p ℓ h e^(2*i) := by
  obtain ⟨G,V,hp,hl,hn,ho,hx,hu⟩ := (sharp (E:=Plane) H he h).2
  refine ⟨G,V,⟨hp,hl,hn,ho⟩,hx,fun i => (hu i).1,fun i => ?_⟩
  rw [pow_mul,sq_amplitude H he,div_eq_iff hx.ne']
  induction i with
  | zero => simp
  | succ i ih => rw [(hu i).2,ih,pow_succ',mul_assoc]

end Relative
end PL01.Family
