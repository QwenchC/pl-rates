import Papers.ShieldPath
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Arena
variable (f : Arena E q ε ω R)

lemma step {χ : ℝ → E} (h : Path ε f.A {(0:E)} f.menu e χ)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, ‖χ u-f.A‖ ≤ R)
    (hd : 0<δ) (ha : δ^2=ε) (hu : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∃ v ∈ f.vault δ, Next ε 0 (time n) (δ • χ t,t^2*level ε e) v := by
  subst ε
  have ht := time_pos n
  let w := t/(1+δ^2*time n)
  have hw : w ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hu.1 (by positivity),?_⟩
    rw [show w=t/(1+δ^2*time n) from rfl,div_le_iff₀ (by positivity)]
    linarith only [hu.2,mul_pos (sq_pos_of_pos hd) ht]
  refine ⟨_,⟨e,χ,w,h,hb,hw,rfl⟩,?_⟩
  let r := √(2*level (δ^2) e/δ^2)
  have hr : δ^2*r^2/2=level (δ^2) e := by
    unfold r
    rw [sq_sqrt (div_nonneg (mul_nonneg (by norm_num) h.height) (sq_nonneg δ))]
    field_simp
  have hh : ‖δ • χ w-δ • χ t‖ ≤ |w-t| *r := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (sqrt_nonneg _))).mp
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,sq_abs]
    have hz := h.travel w hw t hu
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hz
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linear_combination hz - 2*(w-t)^2*hr
  simp only [Next,energy,zero_div,zero_mul,sub_zero]
  exact shrink (sq_pos_of_pos hd) (by norm_num) (by positivity) ht (time_lt n) h.height hr
    (norm_nonneg _) hh


lemma build (hd : 0<δ) (ha : δ^2=ε) (h : f.Legal Y e) :
    ∃ F : Smooth E, Model ε F ∧ Solution (f.vault δ) F := by
  obtain ⟨χ,hχ,hb,_⟩ := h
  apply Trails.realize (z:=δ • χ 0) f.law.ep
  · exact ⟨e,χ,0,hχ,hb,left_mem_Icc.mpr zero_le_one,by simp⟩
  · rintro _ ⟨_,_,u,hp,_,_,rfl⟩
    exact mul_nonneg (sq_nonneg u) hp.height
  · rintro _ ⟨_,_,u,hp,hr,hu,rfl⟩ n
    exact f.step hp hr hd ha hu n

lemma legal_tip (h : f.Legal Y e) : (δ • Y,level ε e) ∈ f.vault δ := by
  obtain ⟨χ,hχ,hb,rfl⟩ := h
  exact ⟨e,χ,1,hχ,hb,right_mem_Icc.mpr zero_le_one,by simp⟩

end Arena

end Arc.Shield

end Coin.Trails
end PL01.Family
