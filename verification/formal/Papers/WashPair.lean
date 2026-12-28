import Papers.ShieldCloak
import Papers.FreeCoordinate
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Arena
def capCost (F : Smooth E) (X : E) := ENNReal.ofReal (min 2 (F.f X))
def baseCost (q : Data) (ε : ℝ) := ModelAt.price q ε-ε^2
structure Precision (δ ε R ν : ℝ) : Prop extends Tolerance ε R ν where
  error : δ*(6*ν*ModelAt.size δ R) ≤ ε^2

lemma cost_bound (F : Smooth E) (X : E) : capCost F X ≤ 2 :=
  (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (by norm_num)

lemma pair_cost (run : f.ModelAt δ F) (law : Precision δ ε R ν)
    (he : ‖G-J‖ ≤ 6*ν) (hg : ∀ Z, ModelAt.price q ε-δ*⟪G,Z⟫ ≤ F.f Z)
    (h : ⟪J,X⟫+⟪J,Y⟫=0) :
    2*ENNReal.ofReal (baseCost q ε) ≤ capCost F X+capCost F Y := by
  have hh : ENNReal.ofReal (baseCost q ε) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact (sub_le_self _ (sq_nonneg _)).trans f.price_le
  have hu (x : E) (hx : F.f x ≤ 2) : baseCost q ε-δ*⟪J,x⟫ ≤ F.f x := by
    have hx' := run.bounded hx
    have hb := (abs_le.mp (abs_real_inner_le_norm (G-J) x)).2.trans
      (mul_le_mul he hx' (norm_nonneg _) (by have := law.pos; positivity))
    rw [inner_sub_left] at hb
    rw [baseCost]
    linarith only [hg x,mul_le_mul_of_nonneg_left hb run.dp.le,law.error]
  rcases le_total 2 (F.f X) with hx|hx
  · have hw : capCost F X=2 := by rw [capCost,min_eq_left hx];norm_num
    rw [hw]
    exact (mul_le_of_le_one_right (by norm_num) hh).trans le_self_add
  rcases le_total 2 (F.f Y) with hy|hy
  · have hw : capCost F Y=2 := by rw [capCost,min_eq_left hy];norm_num
    rw [hw]
    exact (mul_le_of_le_one_right (by norm_num) hh).trans le_add_self
  rw [capCost,capCost,min_eq_right hx,min_eq_right hy,←ENNReal.ofReal_ofNat (n:=2),
    ←ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_le_ofReal (by
    linarith only [hu X hx,hu Y hy,congrArg (fun z => δ*z) h] :
      2*baseCost q ε ≤ F.f X+F.f Y)).trans ENNReal.ofReal_add_le

end PL01.Family.Coin.Trails.Arc.Shield
