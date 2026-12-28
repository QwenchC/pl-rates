import Papers.Ledger
/-! Paper III §8. Two transcripts must be consistent with the same objective.
The comparison uses both cross-support inequalities, including at the tips. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}


def diff (g f : Data E) := (g 1).g-(f 1).g
def len (g f : Data E) := ‖diff g f‖
def corr (g f : Data E) := ⟪(g 0).g, diff g f⟫
def gapAt (g f : Data E) (x : E) := (g 1).test 0 x-(f 1).test 0 x
def pairCost (P T : Law a) (g f : Data E) (Z Z' : Fin 3 → ℝ → E) :=
  cost P T g Z+cost P T f Z'

structure Coupled (a d ζ : ℝ) (g f : Data E) (Z Z' : Fin 3 → ℝ → E) : Prop where
  same : g 0 = f 0
  left : (g 1).x = (g 0).x - (1+d-ζ) • (g 0).g
  right : (f 1).x = (g 0).x - (1+d+ζ) • (g 0).g
  minus : Walks a 0 g Z
  plus : Walks a 0 f Z'
  toLeft : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, (f 1).test 0 (Z i u) ≤ u^2*(g i).rest
  toRight : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, (g 1).test 0 (Z' i u) ≤ u^2*(f i).rest

omit [CompleteSpace E]

lemma affine (g f : Data E) (x y : E) :
    gapAt g f x - gapAt g f y = ⟪diff g f,x-y⟫ := by
  simp only [gapAt,Site.test,zero_div,zero_mul,sub_zero,diff,inner_sub_left,inner_sub_right]
  ring

namespace Coupled
variable (H : Coupled a d ζ g f Z Z')
include H

lemma left_cost (P T : Law a) (ha : 0<a) : cost P T g Z ≤ pairCost P T g f Z Z' :=
  le_add_of_nonneg_right (cost_pos P T H.plus ha)
lemma right_cost (P T : Law a) (ha : 0<a) : cost P T f Z' ≤ pairCost P T g f Z Z' :=
  le_add_of_nonneg_left (cost_pos P T H.minus ha)

lemma first_diff : (g 1).x-(f 1).x = (2*ζ) • (g 0).g := by rw [H.left,H.right];module

lemma gap (i : Fin 3) (hu : u ∈ Icc (0:ℝ) 1) :
    -debt g Z i 1 u ≤ gapAt g f (Z i u) ∧ gapAt g f (Z' i u) ≤ debt f Z' i 1 u := by
  unfold debt Gauge.slack plane gapAt
  constructor <;> linarith only [H.toLeft i u hu,H.toRight i u hu]

lemma tips :
    gapAt g f (g 1).y ∈ Icc 0 (2*ζ*corr g f) ∧
    gapAt g f (f 1).y ∈ Icc (-(2*ζ*corr g f)) 0 ∧
    len g f ^2 ≤ 2*ζ*corr g f := by
  have hz := H.gap 1 (right_mem_Icc.mpr zero_le_one)
  simp only [debt,Gauge.slack,plane,H.minus.tip,H.plus.tip,one_pow,one_mul] at hz
  have hself (s : Site E) : s.test 0 s.y=s.rest := by simp [Site.test]
  rw [hself,hself] at hz
  have he := affine g f (g 1).y (f 1).y
  have hd : (g 1).y-(f 1).y = (2*ζ) • (g 0).g-diff g f := by
    rw [← H.first_diff,Site.y,Site.y,diff]
    abel
  rw [hd,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (g 0).g] at he
  unfold len corr
  simp only [mem_Icc]
  exact ⟨⟨by linarith only [hz],by linarith only [hz,he,sq_nonneg ‖diff g f‖]⟩,
    ⟨by linarith only [hz,he,sq_nonneg ‖diff g f‖],by linarith only [hz]⟩,
    by linarith only [hz,he]⟩

lemma m_pos (hz : 0<ζ) : 0 ≤ corr g f :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans H.tips.2.2) (by positivity)

lemma on_paths (hu : u ∈ Icc (0:ℝ) 1) :
    ⟪diff g f,(g 1).y-Z 1 u⟫ ≤ 2*ζ*corr g f + debt g Z 1 1 u ∧
    -⟪diff g f,(f 1).y-Z' 1 u⟫ ≤ 2*ζ*corr g f + debt f Z' 1 1 u := by
  rw [← affine,← affine]
  constructor <;> linarith only [H.tips.1.2,H.tips.2.1.1,H.gap 1 hu]

lemma at_zero (P T : Law a) (ha : 0<a) (hz : 0<ζ) :
    atom P 1 1 * |d*corr g f + ⟪diff g f,(f 1).g⟫| ≤
      pairCost P T g f Z Z' + 3*atom P 1 1*ζ*corr g f := by
  have h1 := H.gap 0 (right_mem_Icc.mpr zero_le_one)
  rw [H.minus.tip,H.plus.tip,← H.same] at h1
  have he := affine g f (g 0).y (f 1).y
  have hd : (g 0).y-(f 1).y = (d+ζ) • (g 0).g + (f 1).g := by
    rw [Site.y,Site.y,H.right]
    module
  rw [hd,inner_add_right,real_inner_smul_right,real_inner_comm (g 0).g] at he
  have hs : |d*corr g f + ⟪diff g f,(f 1).g⟫| ≤
      debt g Z 0 1 1 + debt f Z' 0 1 1 + 3*ζ*corr g f := by
    have hm := mul_nonneg hz.le (H.m_pos hz)
    have ht := H.tips.2.1
    unfold corr at hm ht ⊢
    have ham := nonneg H.minus 0 1 (right_mem_Icc.mpr zero_le_one)
    have hap := nonneg H.plus 0 1 (right_mem_Icc.mpr zero_le_one)
    exact abs_le.mpr (by constructor <;> linarith only [h1,he,hm,ht.1,ht.2,ham,hap])
  have hu : 0 ≤ atom P 1 1 := measureReal_nonneg
  unfold pairCost
  linarith only [mul_le_mul_of_nonneg_left hs hu,atom_le P H.minus 0 1 1,atom_le P H.plus 0 1 1,
    fee0 P T H.minus ha 1,fee0 P T H.plus ha 1]

end Coupled
end Coin
end TwoQuery.Dual
end PL01.Family
