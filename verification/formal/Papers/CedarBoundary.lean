import Papers.CedarRules
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

def sumEdge (F : ℕ → ℤ) (x : ℤ) (y : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumEdge F x y n*y+F n*x^n

lemma sumEdge_eq (F : ℕ → ℤ) (x : ℤ) {y : ℕ} (hy : 0<y) (n : ℕ) :
    (sumEdge F x y n:ℂ)*y=horner n F ((x:ℂ)/y)*y^n := by
  induction n with
  | zero => simp [sumEdge,horner]
  | succ n ih =>
    have he : horner (n+1) F ((x:ℂ)/y)=horner n F ((x:ℂ)/y)+F n*((x:ℂ)/y)^n :=
      sum_range_succ _ _
    have hne : (y:ℂ)≠0 := by exact_mod_cast hy.ne'
    rw [sumEdge,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_pow,he,pow_succ,
      div_pow]
    rw [ih]
    field_simp

def Grid.readAt (A : Grid) (p : ℕ) (x : ℤ) (y : ℕ) :=
  sumEdge (A.atInt (A.base p 0)) x y (2*A.d)*y

lemma Grid.Small.read (S : A.Small) (p : ℕ) (x : ℤ) {y : ℕ} (hy : 0<y) :
    (A.readAt p x y:ℝ)=(A.predict p (((x:ℝ)/y:ℝ):ℂ)).re*(A.unit*y^(2*A.d):ℝ) := by
  have e : (A.readAt p x y:ℂ)=A.predict p (((x:ℝ)/y:ℝ):ℂ)*(A.unit*y^(2*A.d):ℂ) := by
    have h : ∀ i<2*A.d,A.atInt (A.base p 0) i=A.data 1 p i := by
      intro i hi
      exact (base_ok S p 0).val.get (by rwa [Grid.cols,one_mul])
    rw [readAt,Int.cast_mul,Int.cast_natCast,sumEdge_eq _ _ hy,horner_congr h,
      predict,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]
    rw [← mul_assoc,div_mul_cancel₀ _ A.unitC]
  have e' := congrArg Complex.re e
  rw [Complex.intCast_re,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at e'
  exact e'

end PL01.Family.TwoQuery.Slate
