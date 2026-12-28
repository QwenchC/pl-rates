import Papers.TimeDial
/-! Moving frames. The de-rotated pair has zero derivative. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory

def one (t : ℝ) (x y : E) := cos t • x-sin t • y
def two (t : ℝ) (x y : E) := sin t • x+cos t • y
def Ortho (x y : E) := ‖x‖=1 ∧ ‖y‖=1 ∧ ⟪x,y⟫=0

lemma Ortho.spin_pair (h : Ortho x y) (t : ℝ) : Ortho (one t x y) (two t x y) := by
  rcases h with ⟨hx,hy,ho⟩
  refine ⟨?_,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      hx,hy,ho,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    linarith [sin_sq_add_cos_sq t]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [two,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      hx,hy,ho,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    linarith [sin_sq_add_cos_sq t]
  simp only [one,two,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ho,show ⟪y,x⟫=0 by rw [real_inner_comm,ho],real_inner_self_eq_norm_sq,hx,hy]
  ring

lemma undo (t : ℝ) (x y : E) :
    one t (one (-t) x y) (two (-t) x y)=x ∧ two t (one (-t) x y) (two (-t) x y)=y := by
  simp only [one,two,sin_neg,cos_neg]
  constructor <;> match_scalars <;> nlinarith [sin_sq_add_cos_sq t]

variable {f : ℝ → ℝ} {Y : ℝ → E}
lemma de_spin (hp : HasDerivAt f p s) (hx : HasDerivAt X ((-p) • Y s) s)
    (hy : HasDerivAt Y (p • X s) s) :
    HasDerivAt (fun t => one (-(f t)) (X t) (Y t)) 0 s ∧
    HasDerivAt (fun t => two (-(f t)) (X t) (Y t)) 0 s := by
  have h1 := hp.neg.cos
  have h2 := hp.neg.sin
  constructor
  · convert! (h1.smul hx).sub (h2.smul hy) using 1
    module
  convert! (h2.smul hx).add (h1.smul hy) using 1
  module

end PL01.Family.Interp.Billiard
