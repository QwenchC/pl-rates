import Papers.ReturnPath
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

def InsideBall (g : E → E) (h w : ℝ) (x y : E) :=
  ‖y-(x-h • g x)‖ ≤ w*‖g x‖

def cost (p ℓ h w : ℝ) :=
  if 0<h then factorSq p ℓ h (w/h) else (1-h+w)^2

def costAt (p ℓ ξ δ h : ℝ) := cost p ℓ h (rad ξ δ h)

def Allowed (g : E → E) (ξ δ : ℝ) (x y : E) :=
  ⟪y-(x-ξ • g x),g x⟫=0 ∧ ‖y-(x-ξ • g x)‖ ≤ δ*‖g x‖

def ExactTurn (g : E → E) (ξ δ : ℝ) (x y : E) :=
  ⟪y-(x-ξ • g x),g x⟫=0 ∧ ‖y-(x-ξ • g x)‖ = δ*‖g x‖

def Attain (p ℓ ξ δ h : ℝ) :=
  ∃ (G : Smooth Plane) (v : ℕ → Plane), Admissible G p ℓ ∧ 0<G.f (v 0) ∧
    ∀ i, ExactTurn G.g ξ δ (v i) (v (i+1)) ∧
      G.f (v (i+1))=costAt p ℓ ξ δ h*G.f (v i)

lemma bound_ball (H : Valid p ℓ) (U : Admissible F p ℓ) (hw : 0≤w)
    (B : InsideBall F.g h w x y) : F.f y≤cost p ℓ h w*F.f x := by
  unfold cost
  split
  · rename_i hh
    apply (sharp H (div_nonneg hw hh.le) h).1 F U.pl U.lower U.nn x y
    rwa [Step,abs_of_pos hh,mul_div_cancel₀ _ hh.ne']
  rename_i hh
  have ht : 1≤1-h+w := by linarith only [hh,hw]
  have hx : Step F.g 1 (1-h+w) x y := by
    rw [Step,abs_one,one_mul,show y-(x-(1:ℝ) • F.g x)=
      y-(x-h • F.g x)+(1-h) • F.g x by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hh] : 0≤1-h)]
    unfold InsideBall at B
    linarith only [B]
  have A := (sharp H (zero_le_one.trans ht) 1).1 F U.pl U.lower U.nn x y hx
  simpa only [uncontrolled H ht,amp,sub_self,abs_zero,abs_one,one_mul,zero_add] using A

omit [CompleteSpace E] in
lemma enclose {g : E → E} (A : Allowed g ξ δ x y) (h : ℝ) :
    InsideBall g h (rad ξ δ h) x y := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (rad_nn ..) (norm_nonneg _))).mp
  rw [show y-(x-h • g x)=y-(x-ξ • g x)+(h-ξ) • g x by module,
    norm_add_sq_real,real_inner_smul_right,A.1,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_pow (rad ξ δ h),rad_sq]
  have H := pow_le_pow_left₀ (norm_nonneg _) A.2 2
  rw [mul_pow] at H
  linarith only [H]

theorem upper (H : Valid p ℓ) (U : Admissible F p ℓ) (A : Allowed F.g ξ δ x y) (h : ℝ) :
    F.f y≤costAt p ℓ ξ δ h*F.f x := bound_ball H U (rad_nn ..) (enclose A _)

end Relative.Angular
end PL01.Family
