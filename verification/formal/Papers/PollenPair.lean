import Papers.PalmCloak
import Papers.WashLarge
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

def baseCost (q : Data) (ε ξ : ℝ) := ModelAt.price q ε ξ-ξ^2

lemma pair_cost (run : f.ModelAt δ F) (law : Precision δ ξ R ν)
    (he : ‖G-J‖ ≤ 6*ν) (hg : ∀ Z, ModelAt.price q ε ξ-δ*⟪G,Z⟫ ≤ F.f Z)
    (h : ⟪J,X⟫+⟪J,Y⟫=0) :
    2*ENNReal.ofReal (baseCost q ε ξ) ≤ capCost F X+capCost F Y := by
  have hh : ENNReal.ofReal (baseCost q ε ξ) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact (sub_le_self _ (sq_nonneg _)).trans f.price_le
  have hu (x : E) (hx : F.f x ≤ 2) : baseCost q ε ξ-δ*⟪J,x⟫ ≤ F.f x := by
    have hx' := run.bounded hx
    have hb := (abs_le.mp (abs_real_inner_le_norm (G-J) x)).2.trans
      (mul_le_mul he hx' (norm_nonneg _) (by have := law.pos; positivity))
    rw [inner_sub_left] at hb
    have hl : δ*(6*ν*ModelAt.size δ R) ≤ ξ^2 := law.error
    rw [baseCost]
    linarith only [hg x,mul_le_mul_of_nonneg_left hb run.dp.le,hl]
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
      2*baseCost q ε ξ ≤ F.f X+F.f Y)).trans ENNReal.ofReal_add_le

end PL01.Family.Coin.Trails.Arc.Shield.Haven
