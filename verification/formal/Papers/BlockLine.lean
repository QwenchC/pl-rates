import Papers.BlockRead
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}


lemma separate (hp : 0<p) (hp' : p<1) (he : 0≤e) (r s : ℝ) :
    (|r|+|s| *(1+e))*(1-p) ≤ (2+e)*|r+p*s|+(1+p+e)*|r+s| := by
  have hr : |r| *(1-p) ≤ |r+p*s|+p*|r+s| := by
    rw [← abs_of_pos (sub_pos.mpr hp'),← abs_mul,
      show r*(1-p) = r+p*s-p*(r+s) by ring]
    simpa [abs_mul,abs_of_pos hp] using abs_sub (r+p*s) (p*(r+s))
  have hs : |s| *(1-p) ≤ |r+p*s|+|r+s| := by
    rw [← abs_of_pos (sub_pos.mpr hp'),← abs_mul,
      show s*(1-p) = r+s-(r+p*s) by ring,add_comm |r+p*s|]
    exact abs_sub _ _
  nlinarith only [hr,hs,mul_le_mul_of_nonneg_left hs he]

def ca (p e u : ℝ) := u*(2+e)/(1-p)
def cb (p e u : ℝ) := u*(1+p+e)/(1-p)

namespace Block
variable (K : Block E m n) (H : Valid p ℓ) (L : Anchor D v Y p ℓ e Q)
include H L

lemma line (hp' : p<1) (he : 0≤e) (x : E) (r s : ℝ) :
    -⟪K.J (D.g Y),r • x+s • K.read D H v x⟫ ≤
      ca p e ‖D.g Y‖*‖project K.J x‖*|r+p*s|+
      cb p e ‖D.g Y‖*‖project K.J x‖*|r+s| := by
  let z := project K.J (K.read D H v x)
  let b := project K.J x
  have h0 : ⟪K.J (D.g Y),r • x+s • K.read D H v x⟫ =
      ⟪D.g Y,r • b+s • (z-v)⟫ := by
    rw [dual,map_add,map_smul,map_smul,inner_add_right,inner_add_right,
      real_inner_smul_right (D.g Y) (z-v),inner_sub_right,L.orth,sub_zero,
      ← real_inner_smul_right]
  have h1 : ‖r • b+s • (z-v)‖ ≤ (|r|+|s| *(1+e))*‖b‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_mul,mul_assoc |s|]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (K.read_near D H v L x) (abs_nonneg _))
  rw [h0]
  apply (neg_le_abs _).trans
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hp')
  have h2 := mul_le_mul_of_nonneg_left (separate H.hp hp' he r s)
    (mul_nonneg (norm_nonneg (D.g Y)) (norm_nonneg b))
  change ‖D.g Y‖*((|r|+|s| *(1+e))*‖b‖)*(1-p) ≤
    (ca p e ‖D.g Y‖*‖b‖*|r+p*s|+cb p e ‖D.g Y‖*‖b‖*|r+s|)*(1-p)
  unfold ca cb
  rw [add_mul _ _ (1-p),mul_assoc (_ / _) _ |r+p*s|,div_mul_eq_mul_div,
    div_mul_cancel₀ _ (sub_pos.mpr hp').ne',mul_assoc (_ / _) _ |r+s|,div_mul_eq_mul_div,
    div_mul_cancel₀ _ (sub_pos.mpr hp').ne']
  linarith only [h2]

end Block

end PL01.Family.Relative.OneQuery.Haar
