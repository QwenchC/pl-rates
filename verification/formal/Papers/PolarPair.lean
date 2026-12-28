import Papers.Rides
/-! Oriented frames and first-quadrant arguments. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

def ray (t : ℝ) : R2 := cos t • !₂[1,0]+sin t • !₂[0,1]
def side (t : ℝ) : R2 := -sin t • !₂[1,0]+cos t • !₂[0,1]
def polar (t b c : ℝ) : R2 := b • ray t+c • side t

lemma ray_dot (s t : ℝ) : ⟪ray s,ray t⟫ = cos (t-s) := by
  rw [dot,cos_sub]
  simp [ray];ring

lemma side_dot (s t : ℝ) : ⟪side s,ray t⟫ = sin (t-s) := by
  rw [dot,sin_sub]
  simp [ray,side];ring

lemma nr (t : ℝ) : ‖ray t‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,ray_dot];simp

lemma ns (t : ℝ) : ‖side t‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm2]
  simp [side,sin_sq_add_cos_sq]

lemma proj (t b c : ℝ) : ⟪side t,polar t b c⟫=c := by
  simp [polar,inner_add_right,real_inner_smul_right,side_dot,ns]

lemma mag (t b c : ℝ) : ‖polar t b c‖^2=b^2+c^2 := by
  rw [polar,add_comm,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,side_dot,
    norm_smul,norm_smul]
  simp [ns,nr]
  ring

lemma orient (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (he : d^2=b^2+c^2) (t : ℝ) :
    polar t b c=d • ray (arccos (b/d)+t) := by
  have hbd : b/d ≤ 1 := (div_le_one hd).mpr (by nlinarith)
  have h0 : 0 ≤ b/d := by positivity
  have h1 := cos_arccos (by linarith : -1 ≤ b/d) hbd
  have h2 : sin (arccos (b/d))=c/d := by
    rw [sin_arccos]
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by nlinarith)]
    field_simp;linarith
  ext i
  fin_cases i <;> simp [polar,ray,side,sin_add,cos_add,h1,h2] <;> field_simp <;> ring

lemma ray_d (t : ℝ) : HasDerivAt ray (side t) t := by
  exact ((hasDerivAt_cos t).smul_const (!₂[1,0] : R2)).add
    ((hasDerivAt_sin t).smul_const (!₂[0,1] : R2))

lemma side_d (t : ℝ) : HasDerivAt side (-ray t) t := by
  convert ((hasDerivAt_sin t).neg.smul_const (!₂[1,0] : R2)).add
    ((hasDerivAt_cos t).smul_const (!₂[0,1] : R2)) using 1
  all_goals try rfl
  simp [ray]
  exact add_comm _ _

end Interp.Anchor
end PL01.Family
