import Papers.CloudLocal
/-! Exact quadratic tail beyond a finite radius. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}

namespace Cloud

def rate (b : ℝ) := b/(1+b)
lemma rate_pos (hb : 0 < b) : 0 < rate b := by unfold rate;positivity
lemma rate_lt (hb : 0 ≤ b) : rate b < 1 := (div_lt_one (by positivity)).mpr (by linarith)

def point (o x : E) (b : ℝ) := o + (1/(1+b)) • (x-o)
def datum (m b C : ℝ) (o z : E) : E × ℝ := (z,b/2*‖z-o‖^2+C+m/2*‖z‖^2)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma datum_energy (m : ℝ) :
    energy m (datum m b C o z)=b/2*‖z-o‖^2+C := by simp [energy,datum]

omit [CompleteSpace E] in
lemma data_compare (m : ℝ) (v : E × ℝ) :
    energy m (datum m b C o z) + ⟪b • (z-o),v.1-z⟫ - m/2*‖v.1-z‖^2 =
    C + b/2*‖v.1-o‖^2 - (b+m)/2*‖v.1-z‖^2 := by
  rw [datum_energy,real_inner_smul_left]
  have h := norm_add_sq_real (z-o) (v.1-z)
  rw [show z-o+(v.1-z)=v.1-o by abel] at h
  rw [h];ring

omit [CompleteSpace E] in
lemma far (D : Cloud M o B) (hb : 2 ≤ b) (hC : 0 ≤ C)
    (hz : 2*B^2+C ≤ ‖z-o‖^2/2) :
    Support (hull (expand M o b C)) M.m (datum M.m b C o z) (b • (z-o)) := by
  apply extend_support
  apply Interp.support_iff.mpr
  intro v hv
  simp only [show (datum M.m b C o z).1=z from rfl,data_compare]
  have hn := mul_nonneg D.m.le (sq_nonneg ‖v.1-z‖)
  rcases hv with h|h
  · have h0 := D.energy_nn v h
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (D.bound _ h) 2
    have h2 := norm_pair z o v.1
    rw [norm_sub_rev z v.1, norm_sub_rev o v.1] at h2
    have h3 : ‖v.1-o‖^2+C ≤ ‖v.1-z‖^2 := by linarith only [h1,h2,hz]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ b by linarith)
    linarith only [h0,h4,hn,mul_le_mul_of_nonneg_right hb hC]
  change energy M.m v=b/2*‖v.1-o‖^2+C at h
  linarith only [h,hn,mul_nonneg (show 0 ≤ b by linarith) (sq_nonneg ‖v.1-z‖)]

def limit (b B C : ℝ) := (1+b)*√(2*(2*B^2+C))

lemma outside (D : Cloud M o B) (hb : 2 ≤ b) (hC : 0 ≤ C) (hb' : 0 ≤ b)
    (hx : limit b B C ≤ ‖x-o‖) :
    (D.lift hb' hC).grad x = rate b • (x-o) ∧
    (D.lift hb' hC).value x = rate b/2 * ‖x-o‖^2+C := by
  let z := point o x b
  have hz : z-o=(1/(1+b)) • (x-o) := by simp [z,point]
  have hn : ‖z-o‖ = ‖x-o‖/(1+b) := by
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(1+b))];ring
  have hd : 2*B^2+C ≤ ‖z-o‖^2/2 := by
    have he : √(2*(2*B^2+C)) ≤ ‖z-o‖ := by
      rw [hn,le_div_iff₀' (by positivity)]
      exact hx
    nlinarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2,
      Real.sq_sqrt (show 0 ≤ 2*(2*B^2+C) by positivity)]
  have hg : b • (z-o)=rate b • (x-o) := by rw [hz,smul_smul,rate,mul_one_div]
  have he : x-z = rate b • (x-o) := by
    rw [show x-z=x-o-(z-o) by abel,hz,show rate b = 1-1/(1+b) by unfold rate;field_simp;ring]
    module
  let u := datum M.m b C o z
  have hu : u ∈ (D.lift hb' hC).S := in_hull (S:=expand M o b C) (Or.inr (datum_energy M.m))
  have hs : Support (D.lift hb' hC).S M.m u (x-u.1) := by
    change Support _ _ _ (x-z)
    rw [he,← hg]
    exact D.far hb hC hd
  obtain ⟨h1,h2⟩ := (D.lift hb' hC).hit x hu hs
  refine ⟨h1.trans he,h2.trans ?_⟩
  change energy M.m (datum M.m b C o z)+‖x-z‖^2/2=_
  rw [datum_energy,hn,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,rate]
  field_simp
  ring

end Cloud

end PL01.Family.Ties
