import Papers.NerineGame
import Papers.TrailConstants
import Papers.SeedMatch
import Papers.EncloseExtras
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Table
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
open Trails.Arc.Shield
variable {p x y : ℝ} {n : ℕ}

def sample (p : ℝ) := (tri a₀ K₃ (eta p)).plan
def scale (p v : ℝ) := (v-1+2*W a₀^2*p)/p^(5/3:ℝ)
def evaluation (p x : ℝ) :=
  (2*W a₀^2*(1-p)-((sample p).k-4*W a₀^2*(cost (sample p)+x)))/(1-p)/(root3 p)^2

lemma eta_ratio (hp : 0 < p) (hl : p < 1) :
    eta p=root3 p/root3 (1-p) := Real.div_rpow hp.le (sub_nonneg.mpr hl.le) _

lemma eta_data (hp : 0 < p) (hl : p < 1) :
    0 < eta p ∧ (sample p).D=p/(1-p) ∧ p=(sample p).D/(1+(sample p).D) := by
  have hz := sub_pos.mpr hl
  have he : (sample p).D=p/(1-p) := Trails.cube (div_nonneg hp.le hz.le)
  refine ⟨Real.rpow_pos_of_pos (by positivity : 0 < p/(1-p)) _,he,?_⟩
  rw [he,eq_div_iff (by positivity : (1:ℝ)+p/(1-p)≠0)]
  field_simp
  ring

lemma p_power (hp : 0 < p) : p^(5/3:ℝ)=p*(root3 p)^2 := by
  rw [root3,←Real.rpow_mul_natCast hp.le,show (5/3:ℝ)=1+1/3*(↑(2:ℕ):ℝ) by norm_num,
    Real.rpow_add hp,Real.rpow_one]

lemma scale_mono (hp : 0 < p) {a b : ℝ} (h : a ≤ b) : scale p a ≤ scale p b :=
  div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)

lemma rescale (hp : 0 < p) (hl : p < 1) (x : ℝ) :
    scale p (bound (sample p) x)=evaluation p x := by
  have ht : 0 < root3 p := Real.rpow_pos_of_pos hp _
  have hj := sub_pos.mpr hl
  rw [scale,bound,(eta_data hp hl).2.1,p_power hp,evaluation,show (sample p).W=W a₀ from rfl]
  field_simp
  ring

end PL01.Family.Coin.Seeds.Interval.Table
