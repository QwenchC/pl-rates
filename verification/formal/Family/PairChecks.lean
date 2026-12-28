import Family.PairSample
/-! Two rational stepsize certificates using elementary interval inequalities. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {s d d' Q Q' j j' Γ P t T : ℝ}


lemma Triple.check (M : Triple) (c : ℝ) (hc : 0 < c) (hD : 0 < M.D)
    (hG : c ≤ M.G*M.D-M.A^2) (hU : c ≤ M.minor)
    (hm : -c ≤ M.off) (hp : M.off ≤ c) : M.Feasible := by
  refine ⟨hD,hc.trans_le hU,?_⟩
  have hh := (sq_le_sq₀ (abs_nonneg _) hc.le).mpr (abs_le.mpr ⟨hm,hp⟩)
  rw [sq_abs,pow_two c] at hh
  exact sub_nonneg.mpr (hh.trans (mul_le_mul hG hU hc.le (hc.le.trans hG)))

lemma prod_box {x y a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d) : x*y ∈ Ioo (a*c) (b*d) := by
  have h := ha.trans_lt hx.1
  have h' := hc.trans_lt hy.1
  exact ⟨(mul_le_mul_of_nonneg_right hx.1.le hc).trans_lt (mul_lt_mul_of_pos_left hy.1 h),
    (mul_le_mul_of_nonneg_right hx.2.le h'.le).trans_lt (mul_lt_mul_of_pos_left hy.2 (h.trans hx.2))⟩

namespace Check

lemma G_matrix : (certMatrix G 0.325853 G.d G.d G.Q G.Q 0.1821627 0.00108 0.00106045).Feasible := by
  have h := G_digits.1
  have q := G_digits.2
  have h2 := prod_box (by norm_num) (by norm_num) h h
  have q2 := prod_box (by norm_num) (by norm_num) q q
  have q3 := prod_box (by norm_num) (by norm_num) q q2
  have hq := prod_box (by norm_num) (by norm_num) h q
  have h2q := prod_box (by norm_num) (by norm_num) h2 q
  apply Triple.check _ 0.000000005 (by norm_num)
  all_goals
    simp only [Triple.minor,Triple.off,certMatrix,firstSquare,lastSquare,firstCross,
      lastCross,auxSquare,lastCost,PL01.Family.k,cpoly,G_m,G_n]
    linarith only [h.1,h.2,q.1,q.2,h2.1,h2.2,q2.1,q2.2,q3.1,q3.2,hq.1,hq.2,h2q.1,h2q.2]

lemma G_coeff : Coeff G 0.325853 G.d G.d G.Q G.Q G.j G.j 0.1821627 0.00108 0.00106045 := by
  have hq := G.Qpos
  refine ⟨by norm_num,by positivity,⟨by norm_num,?_⟩,⟨by norm_num,?_⟩,G_matrix⟩ <;>
    linarith only [Gj]

lemma G_rate : pairFactor G.Q G.Q 0.00108 0.00106045 < 0.033287773 ∧
    0.03330375 < G.Q^2 ∧ 0.03328778 < 0.999521*G.Q^2 := by
  have h := G_digits.2
  have h2 := prod_box (by norm_num) (by norm_num) h h
  unfold pairFactor
  constructor
  · linarith only [h.2,h2.2]
  constructor <;> linarith only [h2.1]

lemma C_matrix : (certMatrix C 0.369387 C.d C.d C.Q C.Q 0.1594 0.0042 0.004044).Feasible := by
  have h := C_digits.1
  have q := C_digits.2
  have h2 := prod_box (by norm_num) (by norm_num) h h
  have q2 := prod_box (by norm_num) (by norm_num) q q
  have q3 := prod_box (by norm_num) (by norm_num) q q2
  have hq := prod_box (by norm_num) (by norm_num) h q
  have h2q := prod_box (by norm_num) (by norm_num) h2 q
  apply Triple.check _ 0.0000001 (by norm_num)
  all_goals
    simp only [Triple.minor,Triple.off,certMatrix,firstSquare,lastSquare,firstCross,
      lastCross,auxSquare,lastCost,PL01.Family.k,cpoly,C_m,C_n]
    linarith only [h.1,h.2,q.1,q.2,h2.1,h2.2,q2.1,q2.2,q3.1,q3.2,hq.1,hq.2,h2q.1,h2q.2]

lemma C_coeff : Coeff C 0.369387 C.d C.d C.Q C.Q C.j C.j 0.1594 0.0042 0.004044 := by
  have hq := C.Qpos
  refine ⟨by norm_num,by positivity,⟨by norm_num,?_⟩,⟨by norm_num,?_⟩,C_matrix⟩ <;>
    linarith only [Cj]

lemma C_rate : pairFactor C.Q C.Q 0.0042 0.004044 < 0.026148762 ∧
    0.02627947 < C.Q^2 ∧ 0.02614877 < 0.99503*C.Q^2 := by
  have h := C_digits.2
  have h2 := prod_box (by norm_num) (by norm_num) h h
  unfold pairFactor
  constructor
  · linarith only [h.2,h2.2]
  constructor <;> linarith only [h2.1]

#print axioms G_coeff
#print axioms C_coeff
end Check
end PL01.Family
