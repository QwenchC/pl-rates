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

variable {x b j h P Q R g k J τ p : ℝ} {T : Set ℝ} {Z : Set E} {L : Set (E × ℝ)}
def triad (x m : ℝ) (A B C : E) (i j k : ℝ) :=
  (i/x) • A+(j/m) • B+(k/x) • C
def drift (x m : ℝ) (A B C : E) := triad x m A B C 1 1 1
def bend (x m H b : ℝ) (A B C : E) (r : ℝ) := triad x m A B C r (-b) (H-r)

structure Axes (Z : Set E) (A B C : E) (x m : ℝ) : Prop extends Basis Z A B C x m 0 x where
  x₀ : 0 < x
  m₀ : 0 < m
omit [CompleteSpace E]
namespace Axes
variable (f : Axes Z A B C x m)
include f

lemma first (i j k : ℝ) : ⟪A,triad x m A B C i j k⟫=i := by
  simp only [triad,inner_add_right,real_inner_smul_right,f.aa,f.ab,f.ac,
    mul_zero,add_zero,div_mul_cancel₀ _ f.x₀.ne']
lemma second (i j k : ℝ) : ⟪B,triad x m A B C i j k⟫=j := by
  simp only [triad,inner_add_right,real_inner_smul_right,f.ba,f.bb,f.bc,
    mul_zero,add_zero,zero_add,div_mul_cancel₀ _ f.m₀.ne']
lemma third (i j k : ℝ) : ⟪C,triad x m A B C i j k⟫=k := by
  simp only [triad,inner_add_right,real_inner_smul_right,f.ca,f.cb,f.cc,
    mul_zero,zero_add,div_mul_cancel₀ _ f.x₀.ne']

lemma norm (i j k : ℝ) : ‖triad x m A B C i j k‖^2=i^2/x+j^2/m+k^2/x := by
  rw [←real_inner_self_eq_norm_sq]
  change ⟪(i/x) • A+(j/m) • B+(k/x) • C,triad x m A B C i j k⟫=_
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,f.first,f.second,f.third]
  ring
lemma perp (i j k : ℝ) : Perp Z (triad x m A B C i j k) :=
  ((f.az.smul _).add (f.bz.smul _)).add (f.cz.smul _)
lemma len : ‖drift x m A B C‖^2=2/x+1/m := by rw [drift,f.norm];ring
lemma dot (H b r : ℝ) :
    ⟪drift x m A B C,bend x m H b A B C r⟫=H/x-b/m := by
  change ⟪(1/x) • A+(1/m) • B+(1/x) • C,triad x m A B C r (-b) (H-r)⟫=_
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,f.first,f.second,f.third]
  ring
lemma size (hr : r ∈ Icc (0:ℝ) H) (b : ℝ) :
    ‖bend x m H b A B C r‖^2 ≤ H^2/x+b^2/m := by
  rw [bend,f.norm,neg_sq,add_right_comm,←add_div]
  exact add_le_add (div_le_div_of_nonneg_right
    (by linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]) f.x₀.le) le_rfl
lemma valid (w : Wave p d l τ (H/x-b/m) (H^2/x+b^2/m) H)
    (ev : 2/x+1/m ≤ 1/2+τ) (he : level p e ∈ Icc l 1)
    (hr : r ∈ Icc (0:ℝ) H) (hy : ⟪A,A⟫ ≤ ⟪A,Y⟫) (yo : Perp Z Y)
    (hc : ∀ w ∈ L, Pays Y (drift x m A B C) (bend x m H b A B C r) e w) :
    fits p A Z L Y e := by
  apply (w.motion he (f.len.le.trans ev) (f.size hr b) (f.dot _ _ _)
    (f.first 1 1 1).ge ((f.first _ _ _).le.trans hr.2)).fits hy yo
      (f.perp _ _ _) (f.perp _ _ _) hc
end Axes

end Coin.Trails
end PL01.Family
