import Papers.AngularCost
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}
variable {F : Smooth E} {x y : E}

omit [CompleteSpace E] in
lemma exact_of_ball {g : E → E} (hd : 0≤δ)
    (hl : ‖y-(x-h • g x)‖=rad ξ δ h*‖g x‖)
    (ha : ⟪y-(x-h • g x),g x⟫=(h-ξ)*‖g x‖^2) :
    ExactTurn g ξ δ x y := by
  rw [ExactTurn,show y-(x-ξ • g x)=y-(x-h • g x)-(h-ξ) • g x by module]
  constructor
  · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,ha,sub_self]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
  rw [norm_sub_sq_real,hl,mul_pow,rad_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,ha,mul_pow]
  ring

lemma exact_path {V : ℕ → E} (hd : 0<δ) (hα : 0≤α)
    (hw : α*r=rad ξ δ h) (A : Return.Path F h α r (targetCos ξ δ h) V) (i : ℕ) :
    ExactTurn F.g ξ δ (V i) (V (i+1)) := by
  have ht : V (i+1)-(V i-h • F.g (V i))=α • F.g (V (i+1)) := by
    exact sub_eq_iff_eq_add'.mpr (A.update i)
  apply exact_of_ball (h:=h) hd.le
  · rw [ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg hα,A.lengths,← mul_assoc,hw]
  rw [ht,real_inner_smul_left,A.angle,← mul_assoc,← mul_assoc,hw,targetCos,
    mul_div_cancel₀ _ (rad_pos hd _ _).ne']

lemma interior_hit (H : Interior p ℓ) (hd : 0<δ) (hg : rad ξ δ 1<1) :
    ∃ h, Attain p ℓ ξ δ h := by
  obtain ⟨h,z,v,hh,A,hc⟩ := select H hd hg
  have he := (err_pos ξ hd hh.1.le).le
  have he' := err_lt hg hh.1.le
  have ha := delay_shift H he he' hh.1.le
  obtain ⟨G,V,U,B⟩ := Return.turns H ha (A.pattern he he' hh)
  rw [A.normal he he' hh,hc] at B
  have hw := (paid H he he' hh.1.le).trans (radius_err ξ δ hh.1.le)
  refine ⟨h,G,V,U,B.start,fun i => ⟨exact_path hd ha.nn hw B i,?_⟩⟩
  rw [B.value,sq_amplitude H.valid he,costAt,cost,ite_eq_left (zero_lt_one.trans hh.1)]
  rfl

end Relative.Angular
end PL01.Family
