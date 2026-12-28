import Papers.TrailHull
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

/-- Coordinates of the points are divided by δ. Energies of observations are
1+δ²e. An auxiliary plane (U,b) has value 1+δ²(b-⟪U,y⟫). -/
def level (a e : ℝ) := 1+a*e

structure Path (a : ℝ) (A : E) (Z : Set E) (L : Set (E × ℝ)) (e : ℝ) (χ : ℝ → E) : Prop where
  height : 0 ≤ level a e
  travel : ∀ u ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
    ‖a • (χ u-χ w)‖^2 ≤ (u-w)^2*(2*level a e)
  side : ∀ u ∈ Icc (0:ℝ) 1, ⟪A,A⟫ ≤ ⟪A,χ u⟫
  orth : ∀ u ∈ Icc (0:ℝ) 1, ∀ x ∈ Z, ⟪x,χ u⟫=0
  cut : ∀ u ∈ Icc (0:ℝ) 1, ∀ U b, (U,b) ∈ L →
    1+a*(b-⟪U,χ u⟫) ≤ u^2*level a e

def fits (a : ℝ) (A : E) (Z : Set E) (L : Set (E × ℝ)) (Y : E) (e : ℝ) :=
  ∃ χ, Path a A Z L e χ ∧ χ 1=Y

def cone (δ : ℝ) (A : E) (Z : Set E) (L : Set (E × ℝ)) : Set (E × ℝ) :=
  {v | ∃ e χ u, Path (δ^2) A Z L e χ ∧ u ∈ Icc (0:ℝ) 1 ∧
    v=(δ • χ u,u^2*level (δ^2) e)}

variable {Z : Set E} {L : Set (E × ℝ)} {χ : ℝ → E} {F : Smooth E}

omit [CompleteSpace E] in
lemma fits.tip (h : fits (δ^2) A Z L Y e) : (δ • Y,level (δ^2) e) ∈ cone δ A Z L := by
  obtain ⟨χ,hχ,rfl⟩ := h
  exact ⟨e,χ,1,hχ,right_mem_Icc.mpr zero_le_one,by simp⟩

omit [CompleteSpace E] in
lemma Path.step (h : Path (δ^2) A Z L e χ) (hd : 0<δ) (hu : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∃ v ∈ cone δ A Z L, Next (δ^2) 0 (time n) (δ • χ t,t^2*level (δ^2) e) v := by
  have ht := time_pos n
  let w := t/(1+δ^2*time n)
  have hw : w ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hu.1 (by positivity),?_⟩
    rw [show w=t/(1+δ^2*time n) from rfl,div_le_iff₀ (by positivity)]
    linarith only [hu.2,mul_pos (sq_pos_of_pos hd) ht]
  refine ⟨_,⟨e,χ,w,h,hw,rfl⟩,?_⟩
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

lemma fits.realize (h : fits (δ^2) A Z L Y e) (hd : 0<δ) :
    ∃ F : Smooth E, Model (δ^2) F ∧ Solution (cone δ A Z L) F := by
  obtain ⟨χ,hχ,_⟩ := h
  apply Trails.realize (z:=δ • χ 0) (sq_pos_of_pos hd)
  · exact ⟨e,χ,0,hχ,left_mem_Icc.mpr zero_le_one,by simp⟩
  · rintro _ ⟨_,_,u,hp,_,rfl⟩
    exact mul_nonneg (sq_nonneg u) hp.height
  · rintro _ ⟨_,_,u,hp,hu,rfl⟩ n
    exact hp.step hd hu n

end Coin.Trails
end PL01.Family
