import Family.IPoint
/-! One update of an affine potential indexed by an arbitrary comparison point. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

namespace Ill
open Module Submodule
variable {ε κ H s t z : ℝ} {Y e x v : E} {S : Set (E × ℝ)} {u : E × ℝ}
variable {p r w d ρ C b B α c κ' d' c' u' : ℝ} {F : Smooth E} {G U x' : E}

def advance (x g U : E) (d c : ℝ) := x-g-(2*d*c) • U

def point (F : Smooth E) (x U : E) (d c b : ℝ) :=
  F.f x - b*‖F.g x‖^2 + d*‖U+c • F.g x‖^2

lemma smooth_step (H : Strong F 0)
    (he : x'=advance x (F.g x) U d' c') (hc : d'*c'^2=1/2+b) :
    point F x' U d' c' b ≤ F.f x-‖F.g x‖^2/2+d'*‖U‖^2 := by
  have hh := H x' (x-F.g x+F.g x')
  rw [show x-F.g x+F.g x'-x'=F.g x'+(2*d'*c') • U by rw [he];unfold advance;abel,
    inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right,
    real_inner_comm U (F.g x')] at hh
  have hu := upper_quad F x (x-F.g x+F.g x')
  rw [add_sub_cancel_left] at hu
  unfold point
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [hh,hu,congrArg (fun t => t*‖F.g x'‖^2) hc]

def Bound (F : Smooth E) (x G : E) (d c b u ρ C B : ℝ) :=
  let P := point F x G d c b
  ∀ z, P+ρ*(C*(P-F.f z)+⟪G,z-x⟫-u*‖G‖^2) ≤ B

lemma begin_bound (F : Smooth E) (x : E) (ρ u : ℝ) (hc : c^2=1/2) :
    Bound F x 0 1 c (1/2) u ρ 0 (F.f x) := by
  intro z
  simp only [point,zero_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hc,inner_zero_left,norm_zero]
  linarith

omit [CompleteSpace E] in
lemma update_dot {z g : E} (hc : 0 < c) (hU : U=G+c • g)
    (he : x'=advance x g U d' c') (u' : ℝ) :
    ⟪U,z-x'⟫-u'*‖U‖^2 = ⟪G,z-x⟫-1/(2*c)*‖G‖^2+c*(⟪g,z-x⟫+‖g‖^2/2)
      +(2*d'*c'+1/(2*c)-u')*‖U‖^2 := by
  have hi : 2*c*⟪U,g⟫=‖U‖^2-‖G‖^2+c^2*‖g‖^2 := by
    rw [hU,norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hh : ⟪U,z-x⟫=⟪G,z-x⟫+c*⟪g,z-x⟫ := by rw [hU,inner_add_left,real_inner_smul_left]
  rw [show z-x'=z-x+g+(2*d'*c') • U by rw [he];unfold advance;abel,
      inner_add_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh]
  field_simp
  linarith only [hi]

lemma Bound.step (D : Bound F x G d c (1/2) (1/(2*c)) ρ C B)
    (H : Strong F 0) (hr : 0 < ρ) (hC : 0 ≤ C) (hc : 0 < c)
    (hU : U=G+c • F.g x) (he : x'=advance x (F.g x) U d' c') (he' : d'*c'^2=1/2+b)
    (hd : d' ≤ d) (hl : ρ*(d*c+1/(2*c)+2*d'*c'-u') ≤ d-d') :
    Bound F x' U d' c' b u' ρ (C+c) B := by
  let P := point F x G d c (1/2)
  let T := point F x' U d' c' b
  have hp : P=F.f x-‖F.g x‖^2/2+d*‖U‖^2 := by unfold P point;rw [hU];ring
  have hj : T ≤ P-(d-d')*‖U‖^2 := by linarith only [smooth_step H he he',hp]
  have hk : T ≤ P := by linarith only [hj,mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg ‖U‖)]
  intro z
  change T+ρ*((C+c)*(T-F.f z)+⟪U,z-x'⟫-u'*‖U‖^2) ≤ B
  have ho : (C+c)*(T-F.f z)+⟪U,z-x'⟫-u'*‖U‖^2 ≤
      C*(P-F.f z)+⟪G,z-x⟫-1/(2*c)*‖G‖^2+(d*c+1/(2*c)+2*d'*c'-u')*‖U‖^2 := by
    have hi := H x z
    linarith only [update_dot (z:=z) hc hU he u',mul_le_mul_of_nonneg_left hk (add_pos_of_nonneg_of_pos hC hc).le,
      mul_le_mul_of_nonneg_left hi hc.le,congrArg (fun t => c*t) hp]
  refine le_trans ?_ (D z)
  change _ ≤ P+ρ*(C*(P-F.f z)+⟪G,z-x⟫-1/(2*c)*‖G‖^2)
  linarith only [hj,mul_le_mul_of_nonneg_left ho hr.le,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖U‖)]

theorem Bound.finish (D : Bound F x G d c 0 0 ρ C B)
    (H : Strong F 0) (hr : 0 < ρ) (hC : 0 ≤ C) (hc : 0 < c) (hd : 0 < d) :
    Fence F x (G+c • F.g x) d ρ (C+c) B := by
  intro z
  refine le_trans ?_ (D z)
  simp only [point,zero_mul,sub_zero,inner_add_left,real_inner_smul_left]
  have h := H x z
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hr hc).le,
    show 0 ≤ ρ*C*d*‖G+c • F.g x‖^2 by positivity]
