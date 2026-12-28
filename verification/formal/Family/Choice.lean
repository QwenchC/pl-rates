import Family.Nearest
/-! The exact scalar threshold for two successive sharp nearest line searches. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


namespace Choice

variable {m n c z B X Y L b : ℝ}

def score (m n c z B : ℝ) := m*(c^2/n+(c-z)^2/B)
def obstruction (n c z B : ℝ) := -(B*c)/(n*(c-z))

lemma obstruction_neg (hn : 0 < n) (hc : 0 < c) (hu : z < c) (hB : 0 < B) :
    obstruction n c z B < 0 := by
  unfold obstruction
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hB hc)) (mul_pos hn (sub_pos.mpr hu))

lemma witness (hn : 0 < n) (hu : z < c) (hB : 0 < B)
    (h : 1 < score m n c z B) :
    let b := obstruction n c z B
    B+n*b^2-m*(c*b-(c-z))^2 < 0 := by
  let w := c-z
  have hw : 0 < w := sub_pos.mpr hu
  let S := B*c^2+n*w^2
  have hs : 0 < S := by unfold S;positivity
  have hh : n*B < m*S := by
    change 1 < m*(c^2/n+w^2/B) at h
    field_simp at h
    unfold S
    linarith only [h]
  change B+n*(-(B*c)/(n*w))^2-m*(c*(-(B*c)/(n*w))-w)^2 < 0
  have he : B+n*(-(B*c)/(n*w))^2-m*(c*(-(B*c)/(n*w))-w)^2 =
      (n*B-m*S)*S/(n*w)^2 := by
    unfold S
    field_simp
    ring
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hh) hs) (by positivity)

lemma cauchy (hn : 0 < n) (hB : 0 < B) {u : ℝ} (hu : 0 < u) :
    (c*Y-b)^2 ≤ (c^2/n+u^2/B)*(n*Y^2+B*b^2/u^2) := by
  field_simp
  nlinarith only [sq_nonneg (B*c*b+n*Y*u^2)]

theorem criterion (hm : 0 < m) (hn : 0 < n) (hu : z < c) (hB : 0 < B) :
    score m n c z B ≤ 1 ↔ ∀ b, 0 ≤ B+n*b^2-m*(c*b-(c-z))^2 := by
  constructor
  · intro h b
    have h1 := cauchy (c:=c) (b:=c-z) (Y:=b) hn hB (sub_pos.mpr hu)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (sub_pos.mpr hu).ne')] at h1
    have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ n*b^2+B)
    unfold score at h2
    linarith only [h2,mul_le_mul_of_nonneg_left h1 hm.le]
  · intro h
    exact le_of_not_gt fun h' => (witness hn hu hB h').not_ge (h _)

lemma principal (hm : 0 < m) (hn : 0 < n) (hu : z < c) (hB : 0 < B)
    (h : score m n c z B ≤ 1) : m*c^2 < n := by
  have hlt : m*(c^2/n) < m*(c^2/n+(c-z)^2/B) := mul_lt_mul_of_pos_left
    (lt_add_of_pos_right _ (div_pos (sq_pos_of_pos (sub_pos.mpr hu)) hB)) hm
  rw [← mul_div_assoc] at hlt
  exact (div_lt_one hn).mp (hlt.trans_le h)

theorem strict (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) (hu : z < c) (hB : 0 < B)
    (h : score m n c z B ≤ 1) (hL : 0 ≤ L) (hx : X ≠ 0)
    (hp : 0 < X → m*X^2 < L)
    (hq : 0 < c*Y-X → B*(c*Y-X)^2 < (c-z)^2*L) :
    0 < L+n*Y^2-m*X^2 := by
  rcases lt_or_gt_of_ne hx with hx|hx
  · rcases le_or_gt (c*Y-X) 0 with hy|hy
    · have ht : c*Y ≤ X := sub_nonpos.mp hy
      have hs : X^2 ≤ (c*Y)^2 := by nlinarith only [hx,ht]
      have he : Y < 0 := neg_of_mul_neg_right (ht.trans_lt hx) hc.le
      have hf := mul_lt_mul_of_pos_right (principal hm hn hu hB h) (sq_pos_of_neg he)
      linarith only [hL,hf,mul_le_mul_of_nonneg_left hs hm.le]
    have hl := (div_lt_iff₀ (pow_pos (sub_pos.mpr hu) 2)).mpr
      ((hq hy).trans_eq (mul_comm _ _))
    have h1 := cauchy (c:=c) (b:=c*Y-X) (Y:=Y) hn hB (sub_pos.mpr hu)
    rw [sub_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_right h (by positivity :
      0 ≤ n*Y^2+B*(c*Y-X)^2/(c-z)^2)
    unfold score at h2
    linarith only [h2,hl,mul_le_mul_of_nonneg_left h1 hm.le]
  · linarith only [hp hx,mul_nonneg hn.le (sq_nonneg Y)]

end Choice

namespace Param
variable (κ : Param)

def seqC := rho κ (starZ κ)/κ.d
def seqB := κ.A*κ.n*(1+(starZ κ)^2)^2/(κ.n-κ.m*(starZ κ)^2)
def Xi := Choice.score κ.m κ.n κ.seqC (starZ κ) κ.seqB

lemma cgt : 1 < κ.seqC :=
  (one_lt_div κ.dpos).mpr (crit_gap_high κ (star_spec κ).1.le)

lemma seqBpos : 0 < κ.seqB := by
  have hz : 0 < starZ κ := (star_spec κ).1
  have ht : starZ κ < 1 := (star_interval κ).2
  have hn := κ.npos
  have ha := κ.Apos
  have he : 0 < κ.n-κ.m*(starZ κ)^2 := by
    have h0 : (starZ κ)^2 < 1 := by nlinarith
    unfold Param.n
    nlinarith only [mul_lt_mul_of_pos_left h0 (show (0:ℝ)<1/2 by norm_num),
      mul_le_mul_of_nonneg_right κ.hm (sq_nonneg (starZ κ)),κ.hm]
  unfold seqB
  positivity

end Param

#print axioms Choice.criterion
#print axioms Choice.strict
end PL01.Family
