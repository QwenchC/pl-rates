import Papers.OpalVary
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace Pin
def close (p : Pin) (D : Patch A) (J : Jet) (m : ℕ) : Bool :=
  let n := p.bot D
  p.inner D && J.ok && decide (A.valSize J*(2*A.d)≤1000*A.unit) &&
  decide (10^8*((A.atQ J (p.top D) n-((m*n^(2*A.d):ℕ):ℤ)).natAbs+A.errorQ J n)<A.massQ n)

lemma close_bound {p : Pin} {m : ℕ} (h : p.close D J m=true) :
    (A.valSize J:ℝ)*↑(2*A.d:ℕ)≤1000*A.unit ∧
    |(A.atQ J (p.top D) (p.bot D):ℝ)-(A.massQ (p.bot D):ℝ)*A.real m|+
      A.errorQ J (p.bot D)<A.massQ (p.bot D)/10^8 := by
  simp only [close,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨by exact_mod_cast h.1.2,?_⟩
  have hr : (A.massQ (p.bot D):ℝ)*A.real m=((m*p.bot D^(2*A.d):ℕ):ℝ) := by
    have hp := A.up
    unfold Grid.massQ Grid.real
    push_cast;field_simp
  rw [hr,← Int.cast_natCast (m*_ : ℕ),← Int.cast_sub,← abs_nat_abs,
    lt_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast h.2

lemma close_at {p : Pin} {m : ℕ} {U : ℕ → ℂ}
    (H : D.Tested F) (h : p.close D J m=true)
    (hc : Encloses A (D.coord x) U J (v:ℂ)) (hd : Domain A (D.coord x) U)
    (hs : |D.coord x-D.coord p.val|≤1/10^11) : |v-A.real m|<2/10^8 := by
  have he := h
  simp only [close,Bool.and_eq_true] at he
  have hi := he.1.1.1
  have hn := denom hi
  have hv : |(p.top D:ℝ)/p.bot D|≤1 := by
    rw [← coord H (of_decide_eq_true hi).1]
    exact le_of_lt (inside H hi)
  have hc' := hc.vary_error hd hv hn
  have hx : ‖(D.coord x:ℂ)-(((p.top D:ℝ)/p.bot D:ℝ):ℂ)‖≤1/10^11 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← coord H (of_decide_eq_true hi).1]
    exact hs
  have hh := close_bound h
  have hq := mul_le_mul_of_nonneg_right
    (mul_le_mul hh.1 hx (norm_nonneg _) (by positivity)) (pow_nonneg
      (Nat.cast_nonneg (α:=ℝ) (p.bot D)) (2*A.d))
  have ht := abs_sub_le ((A.massQ (p.bot D):ℝ)*v) (A.atQ J (p.top D) (p.bot D))
    (A.massQ (p.bot D)*A.real m)
  rw [← mul_sub,abs_mul,abs_of_pos (A.massQ_pos hn)] at ht
  have h₀ : (A.massQ (p.bot D):ℝ)=A.unit*(p.bot D:ℝ)^(2*A.d) := by
    simp only [Grid.massQ,Nat.cast_mul,Nat.cast_pow]
  apply lt_of_mul_lt_mul_left _ (A.massQ_pos hn).le
  linarith
end Pin

end PL01.Family.TwoQuery.Slate
