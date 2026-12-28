import Papers.AngularMinimax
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

open _root_.PL01.Family.Balanced

theorem cost_hit (H : Valid p ℓ) (h : ℝ) (hw : 0≤w) :
    ∃ (G : Smooth Plane) (x y : Plane), Admissible G p ℓ ∧ 0<G.f x ∧
      InsideBall G.g h w x y ∧ G.f y=cost p ℓ h w*G.f x := by
  unfold cost
  split
  · rename_i hh
    obtain ⟨G,V,pl,hl,hn,h0,hs,U⟩ := (sharp (E:=Plane) H (div_nonneg hw hh.le) h).2
    have ht := (U 0).1
    rw [Step,abs_of_pos hh,mul_div_cancel₀ _ hh.ne'] at ht
    exact ⟨G,V 0,V 1,⟨pl,hl,hn,h0⟩,hs,ht,(U 0).2⟩
  let G := solution zero_lt_one (le_refl (1:ℝ))
  have A := adm zero_lt_one (le_refl (1:ℝ)) (H.hl'.trans H.hp')
  let x := axes.e
  have g : G.g x=x := by simp [G,solution]
  have f (x : Plane) : G.f x=‖x‖^2/2 := by simp [G,solution];ring
  have hx : ‖x‖=1 := axes.en
  refine ⟨G,x,(1-h+w) • x,⟨?_,A.lower,A.nn,A.attains⟩,?_,?_,?_⟩
  · intro z
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H.hp' zero_le_two) (A.nn z)) (A.pl z)
  · rw [f,hx];norm_num
  · rw [InsideBall,g,show (1-h+w) • x-(x-h • x)=w • x by module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
  rw [f,f,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma perpendicular (g : Plane) : ∃ u : Plane, ‖u‖=1 ∧ ⟪u,g⟫=0 := by
  by_cases he : ⟪axes.e,g⟫=0
  · exact ⟨_,axes.en,he⟩
  let Y := ⟪axes.e,g⟫ • axes.u-⟪axes.u,g⟫ • axes.e
  have hy : Y≠0 := by
    intro hz
    have h : ⟪Y,axes.u⟫=0 := by rw [hz,inner_zero_left]
    rw [show Y=_ from rfl,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      axes.eu,real_inner_self_eq_norm_sq,axes.un] at h
    exact he (by linarith only [h])
  refine ⟨‖Y‖⁻¹ • Y,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hy)]
  unfold Y
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  ring

lemma exact_direction {g : Plane → Plane} {x y : Plane} (A : ExactTurn g ξ δ x y) :
    ∃ u : Plane, ‖u‖=1 ∧ ⟪u,g x⟫=0 ∧ y=x-ξ • g x+(δ*‖g x‖) • u := by
  let Y := y-(x-ξ • g x)
  by_cases he : Y=0
  · obtain ⟨u,hu,hg⟩ := perpendicular (g x)
    refine ⟨u,hu,hg,?_⟩
    rw [← A.2,show y-(x-ξ • g x)=0 from he,norm_zero,zero_smul,add_zero]
    exact sub_eq_zero.mp he
  refine ⟨‖Y‖⁻¹ • Y,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr he)]
  · rw [real_inner_smul_left,show ⟪Y,g x⟫=0 from A.1,mul_zero]
  rw [← A.2,smul_inv_smul₀ (norm_ne_zero_iff.mpr he)]
  unfold Y
  abel

end Relative.Angular
end PL01.Family
