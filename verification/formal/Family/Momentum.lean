import Family.Correlation
/-! A fixed positive momentum on every second step improves on the optimal constant step. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {κ : Param} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {t α B D u₀ : ℝ}


/-- Two gradient calls and no function-value queries. Restart after each pair. -/
def pair (γ β : ℝ) (g : E → E) (x : E) :=
  let y := gd γ g x
  gd γ g y + β • (y-x)

namespace Param
variable (κ : Param)

def limit (B D : ℝ) :=
  min (κ.gain/2) (min (κ.Q/κ.firstCost B) (min (1/κ.nextCost D) (κ.Q^2/(2*κ.gain))))
def bound (δ : ℝ) := κ.Q^2-δ*(κ.gain-δ)

lemma limit_pos (hB : 0 < B) (hD : 0 < D) : 0 < κ.limit B D := by
  have := κ.Qpos
  have := κ.gain_pos
  have := κ.firstCost_pos hB
  have := κ.nextCost_pos hD
  unfold limit
  positivity

lemma bound_interval {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) (κ.limit B D)) :
    0 < κ.bound δ ∧ κ.bound δ < κ.Q^2 := by
  have hg := κ.gain_pos
  have h1 : δ ≤ κ.gain/2 := hd.2.trans (min_le_left _ _)
  have h2 : δ ≤ κ.Q^2/(2*κ.gain) :=
    hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at h2
  unfold bound
  constructor
  · linarith only [h2,mul_pos hd.1 hg,sq_nonneg δ]
  exact sub_lt_self _ (mul_pos hd.1 (by linarith only [hg,h1]))

theorem pair_bound (hB : 0 < B) (hD : 0 < D)
    (hp : angleBound.{u} κ κ.test 1 B) (hm : angleBound.{u} κ κ.test (-1) D)
    {β : ℝ} (hβ : β*(1+κ.d) ∈ Ioc (0:ℝ) (κ.limit B D))
    (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    F.f (pair (1+κ.d) β F.g x) ≤ κ.bound (β*(1+κ.d))*F.f x := by
  let δ := β*(1+κ.d)
  let y := step F (1+κ.d) x
  let z := step F (1+κ.d) y
  have h0 : δ*κ.firstCost B ≤ κ.Q := (le_div_iff₀ (κ.firstCost_pos hB)).mp
    (hβ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h1 : δ*κ.nextCost D ≤ 1 := (le_div_iff₀ (κ.nextCost_pos hD)).mp
    (hβ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he : pair (1+κ.d) β F.g x = z+ -(δ • F.g x) := by
    change z+β • (y-x) = _
    unfold y δ step
    module
  rw [he]
  have hh := (abs_le.mp (F.quadratic z (-(δ • F.g x)))).2
  rw [inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hh
  have H0 : 0 ≤ κ.Q*F.f x-F.f y := sub_nonneg.mpr (κ.star_bound pl hf hn x)
  have H1 : 0 ≤ κ.Q*F.f y-F.f z := sub_nonneg.mpr (κ.star_bound pl hf hn y)
  have H2 : κ.gain*F.f x-κ.firstCost B*(κ.Q*F.f x-F.f y)-κ.nextCost D*(κ.Q*F.f y-F.f z)
      ≤ ⟪F.g z,F.g x⟫ := κ.correlation hp hm pl hf hn x
  change _ ≤ κ.bound δ*F.f x
  unfold bound
  have hd : 0 ≤ δ := hβ.1.le
  linarith only [hh,mul_le_mul_of_nonneg_left (F.descent hn x) (sq_nonneg δ),
    mul_le_mul_of_nonneg_right h0 H0,mul_le_mul_of_nonneg_right h1 H1,mul_le_mul_of_nonneg_left H2 hd]

theorem momentum :
    ∃ β₀ > 0, ∀ β ∈ Ioc (0:ℝ) β₀, ∃ R ∈ Ioo (0:ℝ) (κ.Q^2),
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E), PL F κ.p → Strong F κ.lower → (∀ y, 0 ≤ F.f y) →
      ∀ x, F.f (pair (1+κ.d) β F.g x) ≤ R*F.f x := by
  obtain ⟨B,hB,hp⟩ := exists_angle.{u} κ κ.test_pos (by norm_num : (1:ℝ)^2=1)
  obtain ⟨D,hD,hm⟩ := exists_angle.{u} κ κ.test_pos (by norm_num : (-1:ℝ)^2=1)
  have hh := add_pos zero_lt_one κ.dpos
  refine ⟨κ.limit B D/(1+κ.d),div_pos (κ.limit_pos hB hD) hh,?_⟩
  intro β hβ
  have h : β*(1+κ.d) ∈ Ioc (0:ℝ) (κ.limit B D) :=
    ⟨mul_pos hβ.1 hh,(le_div_iff₀ hh).mp hβ.2⟩
  refine ⟨_,κ.bound_interval h,?_⟩
  intro E _ _ _ F
  exact κ.pair_bound hB hD hp hm h
end Param

#print axioms Param.momentum
end PL01.Family
