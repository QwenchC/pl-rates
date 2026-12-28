import Papers.TrailBasis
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

variable {x R g j h : ℝ}
def star (x m g : ℝ) := -x/2-m-g
def alloc (R g m j : ℝ) := max (R-g-j*m) 0

/-- j denotes the coefficient of A. h is the extra slack of the B plane
for an early contact with the pure A face. -/
structure Root (x m R g l j h : ℝ) : Prop where
  coef : j ∈ Icc (0:ℝ) 1
  extra : h ∈ Icc (0:ℝ) g
  active : (1-j)*h=0
  line : l*x=(1-j)*(x+m)+g+alloc R g m j-h

lemma root (hx : 0<x) (hg : 0 ≤ g) (hR : g ≤ R) (hr : R ≤ m)
    (hl : 0 ≤ l) (hu : l*x ≤ x+m+R) :
    ∃ j h, Root x m R g l j h := by
  have ha : alloc R g m 1=0 := max_eq_right (by linarith only [hr,hg])
  rcases le_total (l*x) g with h|h
  · refine ⟨1,g-l*x,⟨le_rfl.trans zero_le_one,le_rfl⟩,
      ⟨sub_nonneg.mpr h,sub_le_self _ (mul_nonneg hl hx.le)⟩,by ring,?_⟩
    rw [ha];ring
  let f := fun j => (1-j)*(x+m)+g+alloc R g m j
  have hc : Continuous f := by unfold f alloc;fun_prop
  have h₀ : l*x ≤ f 0 := by
    unfold f alloc
    rw [zero_mul,sub_zero,sub_zero,max_eq_left (sub_nonneg.mpr hR)]
    linarith only [hu]
  have h₁ : f 1 ≤ l*x := by
    unfold f
    rw [ha];linarith only [h]
  obtain ⟨u,hw,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show l*x ∈ Icc (f 1) (f 0) from ⟨h₁,h₀⟩)
  exact ⟨u,0,hw,⟨le_rfl,hg⟩,mul_zero _,by rw [sub_zero];exact he.symm⟩

structure Long (x m R g b : ℝ) : Prop where
  x₀ : 0 < x
  m₀ : 0 < m
  g₀ : 0 < g
  H₀ : g < R
  small : R < m
  charge : R^2=4*m*g
  pay : b*(m-(R-g))=(R-g)^2
  b₀ : 0 ≤ b
namespace Long
variable {b : ℝ} (w : Long x m R g b)
include w

lemma budget (hj : j ∈ Icc (0:ℝ) 1) :
    0 ≤ alloc R g m j ∧ alloc R g m j ≤ R-g ∧
    alloc R g m j ≤ (1-j)*m ∧ R-g ≤ j*m+alloc R g m j := by
  unfold alloc
  have hh := mul_nonneg hj.1 w.m₀.le
  exact ⟨le_max_right _ _,max_le (by linarith) (by linarith only [w.H₀]),
    max_le (by linarith only [w.g₀,w.small]) (by linarith only [mul_nonneg (sub_nonneg.mpr hj.2) w.m₀.le]),
    by linarith only [le_max_left (R-g-j*m) 0]⟩

lemma middle (hj : j ∈ Icc (0:ℝ) 1) :
    j*alloc R g m j ≤ (1-j)*g := by
  unfold alloc
  rcases le_total 0 (R-g-j*m) with h|h
  · rw [max_eq_left h]
    apply le_of_mul_le_mul_left _ w.m₀
    linarith only [w.charge,sq_nonneg (2*j*m-R)]
  · rw [max_eq_right h,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hj.2) w.g₀.le

lemma shift (hj : j ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) (R-g))
    (hd : j*m ≤ R-g ∨ r=0) : j*r-(1-j)*b ≤ 0 := by
  rcases hd with hh|hh
  · apply le_of_mul_le_mul_left _ w.m₀
    linarith only [mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hj.1 w.m₀.le),
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr w.H₀.le),
      mul_le_mul_of_nonneg_right hh w.b₀,w.pay]
  · rw [hh,mul_zero,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hj.2) w.b₀)
end Long

end Coin.Trails
end PL01.Family
