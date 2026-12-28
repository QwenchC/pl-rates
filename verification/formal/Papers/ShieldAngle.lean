import Papers.ShieldNormal
import Papers.ShieldBound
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
variable {ν : ℝ}

def ratio (R : ℝ) (X : E) := R/max R ‖X‖
def along (A X : E) := ⟪A,X⟫/⟪A,A⟫
def across (A X : E) := X-along A X • A
def positive (A X : E) := max (along A X) 0 • A+across A X
def clamp (A X : E) (R : ℝ) := ratio R (positive A X)
def guess (A X : E) (R : ℝ) := A+clamp A X R • positive A X
def g0 (ε R : ℝ) (A X : E) := level ε
    (-⟪A,A⟫/2-clamp A X R*max (along A X) 0*⟪A,A⟫)
def mock (δ ε R : ℝ) (A X : E) :=
  let g := δ • X-δ • guess A X R
  (g0 ε R A X+‖g‖^2/2,g)

def Tiny (ν : ℝ) (J X : E) : Prop := |⟪J,X⟫| ≤ ν*‖X‖
def Thin (f : Arena E q ε ω R) (ν : ℝ) (V : E) : Prop :=
  Tiny ν f.B V ∧ Tiny ν f.C V ∧ Tiny ν f.D V
structure Tolerance (ε R ν : ℝ) : Prop where
  pos : 0 < ν
  small : ν ≤ 1/100
  width : 2*ν*(R+100) ≤ ε

omit [CompleteSpace E]
omit [InnerProductSpace ℝ E] in
lemma ratio_mem (hr : 0<R) (X : E) : ratio R X ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos hr (lt_max_of_lt_left hr),
    (div_le_one (lt_max_of_lt_left hr)).mpr (le_max_left _ _)⟩

omit [InnerProductSpace ℝ E] in
lemma ratio_upper (hr : 0<R) (X : E) : ratio R X*‖X‖ ≤ R :=
  (mul_le_mul_of_nonneg_left (le_max_right R _) (ratio_mem hr X).1.le).trans_eq
    (div_mul_cancel₀ _ (lt_max_of_lt_left hr).ne')

omit [InnerProductSpace ℝ E] in
lemma at_cap (hr : 0<R) (h : ratio R X < 1) : ratio R X*‖X‖=R := by
  have hh : R < ‖X‖ := by
    by_contra! he
    rw [ratio,max_eq_left he,div_self hr.ne'] at h
    exact lt_irrefl _ h
  rw [ratio,max_eq_right hh.le,div_mul_cancel₀ _ (hr.trans hh).ne']

lemma ratio_norm (hr : 0<R) (X : E) : ‖ratio R X • X‖=ratio R X*‖X‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ratio_mem hr X).1]

lemma split_axis (A X : E) : X=along A X • A+across A X := by
  rw [across,add_sub_cancel]

lemma across_orth (ha : ⟪A,A⟫ ≠ 0) (X : E) : ⟪A,across A X⟫=0 := by
  rw [across,inner_sub_right,real_inner_smul_right,along,div_mul_cancel₀ _ ha,sub_self]

lemma across_le (ha : ⟪A,A⟫ ≠ 0) (X : E) : ‖across A X‖ ≤ ‖positive A X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [positive,norm_add_sq_real,real_inner_smul_left,across_orth ha]
  linarith only [sq_nonneg ‖max (along A X) 0 • A‖]

lemma Tiny.drop (h : Tiny ν U X) (ha : ⟪U,A⟫=0) (hk : ‖X‖ ≤ 2*‖across A X‖)
    (hp : 0 ≤ ν) : Tiny (2*ν) U (across A X) := by
  unfold Tiny at *
  rw [across,inner_sub_right,real_inner_smul_right,ha,mul_zero,sub_zero]
  unfold across at hk
  linarith only [h,mul_le_mul_of_nonneg_left hk hp]

lemma Tiny.shift (h : Tiny ν U V) (hc : 0 ≤ c) (ht : ν*(c*‖V‖) ≤ ε) :
    |⟪U,c • V⟫| ≤ ε := by
  rw [real_inner_smul_right,abs_mul,abs_of_nonneg hc]
  unfold Tiny at h
  linarith only [mul_le_mul_of_nonneg_left h hc,ht]

end Arc.Shield

end Coin.Trails
end PL01.Family
