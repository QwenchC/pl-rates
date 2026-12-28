import Papers.NerineCosts
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}

lemma Ready.cost (g : Ready q) (h : 0 < margin q) : 0 ≤ cost q := by
  have h₀ := g.base
  have h₁ := g.linear
  have h₂ : 0 ≤ quad q := abs_nonneg _
  have hd := g.diam
  unfold Interval.cost
  positivity

lemma complete (g : Ready q) (h : 0 < margin q) {a p x : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hx : p ≤ x+diam q*a) :
    base q*a^2+linear q*a*p+quad q*p^2 ≤ cost q*a^2+q.L/2*x^2 := by
  have hh : 0 ≤ quad q := abs_nonneg _
  have pay : (linear q+2*quad q*diam q)*a*x ≤
      margin q*x^2+(linear q+2*quad q*diam q)^2/(4*margin q)*a^2 := by
    field_simp
    linarith only [sq_nonneg (2*margin q*x-(linear q+2*quad q*diam q)*a)]
  have h₁ := mul_le_mul_of_nonneg_left hx (mul_nonneg g.linear ha)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hx 2) hh
  have hg : margin q*x^2=(q.L/2-quad q)*x^2 := rfl
  rw [hg] at pay
  unfold cost
  linarith only [h₁,h₂,pay]

variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

theorem combine (r : Sample q F n A B P H U V X) (g : Ready q)
    (h : 0 < margin q) (m : Model q.D F) :
    q.k*q.D*F.f 0 ≤ F.f 0-midLoss q F A B n+(cost q+mesh q n)*‖A‖^2 := by
  have hu := r.cost g
  rw [g.balance.exact,r.middle] at hu
  have hi := errors g (e:=extra q F A) (m.fees g.hp _ _)
    (r.long g m) (r.size g m) (r.mean_size g) P
  have hx : ‖P‖ ≤ ‖P+shift q F A 1‖+diam q*‖A‖ := by
    have hb := norm_sub_le (P+shift q F A 1) (shift q F A 1)
    rw [add_sub_cancel_right] at hb
    exact hb.trans (add_le_add le_rfl (shift_size g F A (right_mem_Icc.mpr zero_le_one)))
  linarith only [hu,hi,r.dues g m,r.retention g m,r.output g,
    complete g h (norm_nonneg A) (norm_nonneg P) hx,
    mul_nonneg g.μ (m.fees g.hp 0 (q.siteT A)),
    mul_nonneg g.middle (finalFees_nn (A:=A) (B:=B) (P:=P) (H:=H) g m)]

end PL01.Family.Coin.Seeds.Interval
