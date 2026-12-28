import Papers.SeedResidual
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

structure Reserve (q : Plan) (c : Core) (G : ℝ) : Prop where
  high : d₂ q ≤ 0.001
  cross : d₁ q c+2*1.708*q.t*d₂ q ≤ 9.26*q.t^2
  low : d₀ q c G+1.708*q.t*d₁ q c+(1.708*q.t)^2*d₂ q+0.06*q.t^3 ≤ q.cost

variable {c : Core} {G : ℝ}

lemma Good.nonneg (g : Good q) (c : Core) : 0 ≤ d₁ q c := by
  have hw := g.width
  have hl := g.L.1
  have ht := g.t.1
  have ho := g.om
  unfold d₁ weight Plan.extra₁
  positivity

lemma pay {a x t : ℝ} (ht : t ∈ Ioc 0 0.0004) :
    9.26*t^2*a*x ≤ 0.145*x^2+0.06*t^3*a^2 := by
  have h := sq_nonneg (0.29*x-9.26*t^2*a)
  linarith only [h,mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (pow_nonneg ht.1.le 3) (sq_nonneg a)),
    mul_nonneg (pow_nonneg ht.1.le 3) (sq_nonneg a)]

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma Reserve.bound (r : Reserve q c G) (g : Good q) (A P : E) :
    d₀ q c G*‖A‖^2+d₁ q c*‖A‖*‖P‖+d₂ q*‖P‖^2 ≤ target q A P+q.cost*‖A‖^2 := by
  let x := max (‖P‖-1.708*q.t*‖A‖) 0
  let y := 1.708*q.t*‖A‖+x
  have hx : 0 ≤ x := le_max_right _ _
  have hy : ‖P‖ ≤ y := by
    have h : ‖P‖-1.708*q.t*‖A‖ ≤ x := le_max_left _ _
    unfold y
    linarith only [h]
  have hd : 0 ≤ d₂ q := abs_nonneg _
  apply le_trans (b:=d₀ q c G*‖A‖^2+d₁ q c*‖A‖*y+d₂ q*y^2)
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy
      (mul_nonneg (g.nonneg c) (norm_nonneg _)))) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hy 2) hd)
  change _ ≤ (1-q.a)/2*x^2+_
  unfold y
  linarith only [mul_le_mul_of_nonneg_right r.low (sq_nonneg ‖A‖),
    mul_le_mul_of_nonneg_right r.cross (mul_nonneg (norm_nonneg A) hx),
    mul_le_mul_of_nonneg_right (show 0.145+d₂ q ≤ (1-q.a)/2 by linarith only [r.high,g.a.2])
      (sq_nonneg x),pay g.t (a:=‖A‖) (x:=x)]

namespace Run
variable (r : Run q F A B P H U V X)
include r

lemma combine (g : Good q) (m : Model q.D F) (z : Balanced q G)
    (h : Retention q c) (w : Reserve q c G) :
    q.k*q.D*F.f 0 ≤ F.f 0-raw q F A B P H+q.cost*‖A‖^2 := by
  have hh := mul_le_mul_of_nonneg_left (r.test_bound g m) g.t.1.le
  have hu := r.cost g
  rw [z.exact,r.middle] at hu
  have hi := errors q c G (extra q F A) (r.long g m) (r.size g m) (r.travel g).1 P
  linarith only [hh,hu,hi,r.energy g m,r.retained g m h,w.bound g A P,
    mul_nonneg g.μ (m.fees g.hp 0 (q.siteT A)),
    mul_nonneg g.middle (finalFees_nn (A:=A) (B:=B) (P:=P) (H:=H) g m)]
end Run

end Coin.Seeds
end PL01.Family
