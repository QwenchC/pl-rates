import Family.Transport
/-! The first and third gradients must have a positive inner product near the two-step worst case. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {κ : Param} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {t α B D u₀ : ℝ}


namespace Param
variable (κ : Param)
def test := κ.budget/(4*(κ.Q*k κ κ.d+κ.d*κ.n))
def fraction := min 1 (κ.budget/(4*(κ.Q/2+κ.d^2)*κ.V))
def extra := κ.budget*κ.fraction/2
def denominator := κ.d*κ.fraction*k κ κ.d
def gain := κ.budget*κ.fraction/κ.denominator
def firstCost (B : ℝ) :=
  (2*κ.Q*κ.n*κ.p*κ.fraction+κ.Q*k κ κ.d*κ.fraction*B+(1+1/(2*κ.extra))*κ.W κ.fraction)/
    κ.denominator
def nextCost (D : ℝ) :=
  (1+κ.d*κ.n*κ.fraction*D)/κ.denominator

lemma test_pos : 0 < κ.test := by
  have := κ.Qpos
  have := κ.budget_pos
  have := κ.dpos
  have := κ.kpos
  have := κ.npos
  unfold test
  positivity
lemma frac_pos : 0 < κ.fraction := by
  have := κ.Qpos
  have := κ.budget_pos
  have := κ.Vpos
  unfold fraction
  positivity
lemma extra_pos : 0 < κ.extra := half_pos (mul_pos κ.budget_pos κ.frac_pos)
lemma denominator_pos : 0 < κ.denominator := mul_pos (mul_pos κ.dpos κ.frac_pos) κ.kpos
lemma gain_pos : 0 < κ.gain := div_pos (mul_pos κ.budget_pos κ.frac_pos) κ.denominator_pos

lemma firstCost_pos (hB : 0 < B) : 0 < κ.firstCost B := by
  have := κ.frac_pos
  have := κ.extra_pos
  have := κ.denominator_pos
  have := κ.kpos
  have := κ.Qpos
  have := κ.npos
  have := κ.pl_pos
  have := κ.Wpos κ.frac_pos.le
  unfold firstCost
  positivity
lemma nextCost_pos (hD : 0 < D) : 0 < κ.nextCost D := by
  have := κ.frac_pos
  have := κ.denominator_pos
  have := κ.dpos
  have := κ.npos
  unfold nextCost
  positivity

lemma allowance :
    (κ.Q*k κ κ.d+κ.d*κ.n)*κ.test*κ.fraction+
    (κ.Q/2+κ.d^2)*κ.fraction^2*κ.V+κ.extra ≤ κ.budget*κ.fraction := by
  have hh := κ.kpos
  have hq := κ.Qpos
  have hd := κ.dpos
  have hn := κ.npos
  have hv := κ.Vpos
  have h1 : (κ.Q*k κ κ.d+κ.d*κ.n)*κ.test = κ.budget/4 := by
    rw [test]
    field_simp
  have h2 : κ.fraction ≤ κ.budget/(4*(κ.Q/2+κ.d^2)*κ.V) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h2
  rw [h1,extra]
  linarith only [mul_le_mul_of_nonneg_right h2 κ.frac_pos.le]

theorem correlation (hp : angleBound.{u} κ κ.test 1 B) (hm : angleBound.{u} κ κ.test (-1) D)
    (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    let y := step F (1+κ.d) x
    let z := step F (1+κ.d) y
    κ.gain*F.f x-κ.firstCost B*(κ.Q*F.f x-F.f y)-κ.nextCost D*(κ.Q*F.f y-F.f z)
      ≤ ⟪F.g z,F.g x⟫ := by
  intro y z
  have h1 : 1*⟪F.g y,F.g x⟫ ≤ κ.test*F.f x+B*(κ.Q*F.f x-F.f y) := hp F pl hf hn x
  have h2 : -1*⟪F.g z,F.g y⟫ ≤ κ.test*F.f y+D*(κ.Q*F.f y-F.f z) := hm F pl hf hn y
  have h3 : F.f y ≤ F.f x := (κ.star_bound pl hf hn x).trans (mul_le_of_le_one_left (hn x) κ.Qlt.le)
  have ha := mul_le_mul_of_nonneg_left h3 κ.test_pos.le
  have h4 := κ.transport pl hf hn x ⟨κ.frac_pos.le,min_le_left _ _⟩ κ.extra_pos
  change F.f z-κ.d*κ.fraction*⟪F.g z,link κ κ.d (F.g x) (F.g y)⟫ ≤
    κ.Q*F.f y+κ.Q*κ.fraction*⟪F.g y,link κ κ.d (F.g x) (F.g y)⟫+_+_ at h4
  simp only [link,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h4
  have H1 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (mul_nonneg κ.Qpos.le κ.frac_pos.le) κ.kpos.le)
  have H2 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left ha _))
    (mul_nonneg (mul_nonneg κ.dpos.le κ.frac_pos.le) κ.npos.le)
  have H3 := mul_le_mul_of_nonneg_left (pl y)
    (mul_nonneg (mul_nonneg κ.Qpos.le κ.frac_pos.le) κ.npos.le)
  have H4 := mul_le_mul_of_nonneg_right κ.allowance (hn x)
  rw [gain,firstCost,nextCost,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← sub_div,← sub_div,div_le_iff₀ κ.denominator_pos]
  unfold denominator
  unfold budget at H4 ⊢
  linarith only [H1,H2,H3,H4,h4]

#print axioms correlation
end Param
end PL01.Family
