import Papers.ConvexBest
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}

def rad (ξ δ h : ℝ) := √((h-ξ)^2+δ^2)
def err (ξ δ h : ℝ) := rad ξ δ h/h
def targetCos (ξ δ h : ℝ) := (h-ξ)/rad ξ δ h

lemma rad_nn (ξ δ h : ℝ) : 0≤rad ξ δ h := sqrt_nonneg _
lemma rad_sq (ξ δ h : ℝ) : rad ξ δ h^2=(h-ξ)^2+δ^2 := sq_sqrt (by positivity)
lemma rad_cont (ξ δ : ℝ) : Continuous (rad ξ δ) := by unfold rad;fun_prop
lemma rad_lt (hd : 0<δ) (ξ h : ℝ) : |h-ξ|<rad ξ δ h := by
  apply (sq_lt_sq₀ (abs_nonneg _) (rad_nn ..)).mp
  rw [sq_abs,rad_sq]
  linarith only [sq_pos_of_pos hd]
lemma rad_pos (hd : 0<δ) (ξ h : ℝ) : 0<rad ξ δ h :=
  (abs_nonneg _).trans_lt (rad_lt hd _ _)

lemma rad_mono (δ : ℝ) (hh : ξ≤h) (hk : h≤k) : rad ξ δ h≤rad ξ δ k := by
  apply (sq_le_sq₀ (rad_nn ..) (rad_nn ..)).mp
  rw [rad_sq,rad_sq]
  exact add_le_add_left (pow_le_pow_left₀ (sub_nonneg.mpr hh) (by linarith only [hk]) 2) _

lemma target_cont (ξ : ℝ) (hd : 0<δ) : Continuous (targetCos ξ δ) :=
  (continuous_id.sub continuous_const).div (rad_cont ..) fun _ => (rad_pos hd _ _).ne'

lemma target_between (hd : 0<δ) (ξ h : ℝ) : targetCos ξ δ h ∈ Ioo (-1) 1 := by
  rw [mem_Ioo,← abs_lt, targetCos,abs_div,abs_of_pos (rad_pos hd _ _)]
  exact (div_lt_one (rad_pos hd _ _)).mpr (rad_lt hd ..)

lemma err_cont (ξ δ : ℝ) : ContinuousOn (err ξ δ) (Icc 1 2) :=
  (rad_cont ..).continuousOn.div continuousOn_id fun _ h => (zero_lt_one.trans_le h.1).ne'

lemma err_pos (ξ : ℝ) (hd : 0<δ) (hh : 1≤h) : 0<err ξ δ h :=
  div_pos (rad_pos hd _ _) (zero_lt_one.trans_le hh)

lemma radius_err (ξ δ : ℝ) (hh : 1≤h) : h*err ξ δ h=rad ξ δ h :=
  mul_div_cancel₀ _ (zero_lt_one.trans_le hh).ne'

lemma contracting (hg : rad ξ δ 1<1) : 0<ξ ∧ ξ<2 := by
  have ht := pow_lt_pow_left₀ hg (rad_nn ..) (show (2:ℕ)≠0 by decide)
  rw [rad_sq] at ht
  constructor <;> nlinarith only [ht,sq_nonneg δ]

lemma err_lt (hg : rad ξ δ 1<1) (hh : 1≤h) : err ξ δ h<1 := by
  have hp := zero_lt_one.trans_le hh
  rw [err,div_lt_one hp,← sq_lt_sq₀ (rad_nn ..) hp.le,rad_sq]
  have ht := pow_lt_pow_left₀ hg (rad_nn ..) (show (2:ℕ)≠0 by decide)
  rw [rad_sq] at ht
  nlinarith only [ht,mul_nonneg (contracting hg).1.le (sub_nonneg.mpr hh)]

end Relative.Angular
end PL01.Family
