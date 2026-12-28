import Papers.TrailCloud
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

variable {Z : Set E} {L : Set (E × ℝ)} {χ : ℝ → E} {F : Smooth E}

def Reads (δ : ℝ) (F : Smooth E) (x z U : E) (e : ℝ) : Prop :=
  F.g (z+δ • x)=z-δ • U ∧ F.f (z+δ • x)=level (δ^2) e+‖z-δ • U‖^2/2
def EA (A : E) := -⟪A,A⟫/2
def origin (A : E) : E × ℝ := (A,EA A+⟪A,A⟫)

namespace Solution
variable (s : Solution (cone δ A Z L) F)
include s

lemma read (hx : z ∈ Z) (h : fits (δ^2) A Z L Y e) {x : E} (hy : Y=x+U)
    {b : ℝ} (hb : (U,b) ∈ L) (he : b=e+⟪U,Y⟫) : Reads δ F x z U e := by
  have hyz : z+δ • x-δ • Y=z-δ • U := by rw [hy];module
  have hw : Support (cone δ A Z L) 0 (δ • Y,level (δ^2) e) (z+δ • x-δ • Y) := by
    rintro _ ⟨u,χ,t,hχ,ht,rfl⟩
    have hf := hχ.cut _ ht _ _ hb
    have hz : ⟪z,Y⟫=0 := by
      obtain ⟨W,hW,rfl⟩ := h
      exact hW.orth _ (right_mem_Icc.mpr zero_le_one) _ hx
    simp only [hyz,zero_smul,add_zero,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,hχ.orth _ ht _ hx,hz]
    rw [he] at hf
    rw [level]
    linarith only [hf]
  obtain ⟨h₁,h₂⟩ := s.hit h.tip _ hw
  rw [hyz] at h₁ h₂
  exact ⟨h₂,h₁⟩

lemma start (hx : z ∈ Z) (h : fits (δ^2) A Z L A (EA A)) (ha : origin A ∈ L) :
    F.g z=z-δ • A ∧ F.f z=1+‖z‖^2/2 := by
  have hv := s.read hx h (show A=(0:E)+A by simp) (b:=EA A+⟪A,A⟫) ha rfl
  have hz : ⟪z,A⟫=0 := by
    obtain ⟨W,hW,hY⟩ := h
    rw [←hY]
    exact hW.orth _ (right_mem_Icc.mpr zero_le_one) _ hx
  simp only [Reads,smul_zero,add_zero] at hv
  refine ⟨hv.1,?_⟩
  rw [hv.2,level,EA,norm_sub_sq_real,real_inner_self_eq_norm_sq,
    real_inner_smul_right,hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma before (hx : z ∈ Z) (h : fits (δ^2) A Z L A (EA A)) (ha : origin A ∈ L)
    (hl : l ≤ 0) : Reads δ F (l • A) z ((1-l) • A) (EA A) := by
  have hz : ⟪z,A⟫=0 := by
    obtain ⟨W,hW,hY⟩ := h
    rw [←hY]
    exact hW.orth _ (right_mem_Icc.mpr zero_le_one) _ hx
  have he : z+δ • l • A-δ • A=z-δ • (1-l) • A := by module
  have hw : Support (cone δ A Z L) 0 (δ • A,level (δ^2) (EA A)) (z+δ • l • A-δ • A) := by
    rintro _ ⟨u,χ,t,hχ,ht,rfl⟩
    have hf := hχ.cut _ ht A (EA A+⟪A,A⟫) ha
    simp only [he,zero_smul,add_zero,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,hχ.orth _ ht _ hx,hz]
    rw [level]
    linarith only [hf,mul_nonpos_of_nonpos_of_nonneg hl
      (mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr (hχ.side t ht)))]
  obtain ⟨h₁,h₂⟩ := s.hit h.tip _ hw
  rw [he] at h₁ h₂
  exact ⟨h₂,h₁⟩

lemma out {J : ℝ} (hc : (C,-J+⟪C,C⟫/2) ∈ L) (hy : ⟪C,Y⟫=0) :
    1-δ^2*J ≤ F.f Y := by
  have hw : ∀ w ∈ cone δ A Z L, 1+δ^2*(-J+⟪C,C⟫/2)-⟪δ • C,w.1⟫ ≤ w.2 := by
    rintro _ ⟨u,χ,t,hχ,ht,rfl⟩
    rw [real_inner_smul_left,real_inner_smul_right]
    linarith only [hχ.cut _ ht _ _ hc]
  have h := s.guard _ _ hw Y
  rw [real_inner_smul_left,hy,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_self_eq_norm_sq] at h
  linarith only [h]
end Solution

end Coin.Trails
end PL01.Family
