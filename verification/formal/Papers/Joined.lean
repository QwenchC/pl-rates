import Papers.Annulus
/-! A single well separated site and the data used at the next scale. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap
open Remote Remote.Tilt
namespace Window
variable (D : Window p ℓ H Q θ) (T : Tilt Four Plane)

def val (b δ : ℝ) := joinAt D.insideRadius (D.left T b) (D.right T b δ)
def vec (b δ : ℝ) := joinAt D.insideRadius (D.leftG T b) (D.rightG T b δ)
def width (δ : ℝ) := max (D.insideRadius+4) (Remote.radius δ)
def mag (b : ℝ) := exp (-b)*D.r
lemma mag_pos (b : ℝ) : 0 < D.mag b := mul_pos (exp_pos _) D.pos
lemma width_pos (δ : ℝ) : 0 < D.width δ :=
  lt_of_lt_of_le (exp_pos _) (le_max_right ..)

lemma find (hb : 0 < b) : ∃ δ > 0, Local p ℓ 1 (D.val T b δ) (D.vec T b δ) := by
  obtain ⟨δ,hd,he,hs⟩ := (T.adapted 3 b).flat_model (D.insideRadius+6) D.good D.hpos
    D.hl.2 D.hA D.hpl
  exact ⟨δ,hd,join_models (dilation (D.model T) b) (multiplier he D.hA.1)
    (D.agrees T hb hd hs)⟩

lemma common (b : ℝ) (hd : 0 < δ) {v : Four} (hv : D.width δ ≤ ‖v‖) :
    D.val T b δ v=D.a*D.A.f (T.P v) ∧
      D.vec T b δ v=D.a • adjoint T.P (D.A.g (T.P v)) := by
  obtain ⟨h,h'⟩ := max_le_iff.mp hv
  have hn : ¬‖v‖ ≤ D.insideRadius+3 := by linarith only [h]
  simp only [val,vec,joinAt,ite_eq_right hn]
  exact D.right_off T b hd h'

lemma middle (he : T.e=D.e) (b δ : ℝ) :
    D.val T b δ 0=exp (-b)^2*D.cost ∧ ‖(-D.mag b) • T.u-D.vec T b δ 0‖≤θ*‖D.vec T b δ 0‖ := by
  have h : ‖(0:Four)‖ ≤ D.insideRadius+3 := by rw [norm_zero];linarith only [D.inner_pos]
  simp only [val,vec,joinAt,ite_eq_left h,left,leftG,smul_zero,(D.center T he).1,mag]
  refine ⟨trivial,?_⟩
  rw [← mul_neg,← smul_smul,← smul_sub,norm_smul,norm_smul,mul_left_comm θ]
  exact mul_le_mul_of_nonneg_left (D.center T he).2 (norm_nonneg _)

lemma toward (hb : 0 < b) (δ : ℝ) {v : Four} (hv : v ≠ 0) (hp : T.P v=0) (ho : ⟪T.u,v⟫=0) :
    exp (-b)^2*D.cost < D.val T b δ v := by
  unfold val joinAt
  split_ifs
  · apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos (exp_pos _))
    exact D.enter _ _ (by rw [map_smul];simp [T.mix_at,hp,ho]) (smul_ne_zero (exp_pos _).ne' hv)
  exact D.right_start T hb δ hp ho

lemma reach (hb : 0 < b) (δ : ℝ) : H*D.mag b < D.insideRadius+3 ∧ H*D.mag b < D.width δ := by
  have h := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)) D.pos.le
  have h1 := mul_le_mul_of_nonneg_left h D.hH.le
  have h2 : H*D.mag b < D.insideRadius+3 := by
    unfold mag insideRadius
    linarith only [abs_nonneg D.rad,h1]
  exact ⟨h2,lt_of_lt_of_le (by linarith only [h2] : H*D.mag b < D.insideRadius+4) (le_max_left ..)⟩

end Window
end PL01.Family.Ties
