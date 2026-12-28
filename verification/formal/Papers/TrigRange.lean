import Papers.SincSlope
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

def S (x : ℝ) := sin x/x
def V (x : ℝ) := (1-cos x)/x^2
def P (x : ℝ) := delta x/x^3
def W (x : ℝ) := (1-S (2*x))/x^2
def D (x t : ℝ) := (S (x*(1-2*t))-S x)/(x^2*t)

lemma S_pos (hx : 0<x) (ht : x<π) : 0<S x :=
  div_pos (sin_pos_of_pos_of_lt_pi hx ht) hx
lemma V_nonneg (x : ℝ) : 0≤V x := div_nonneg (sub_nonneg.mpr (cos_le_one x)) (sq_nonneg _)
lemma P_pos (hx : 0<x) (ht : x<π) : 0<P x := div_pos (delta_mono hx ht) (pow_pos hx _)
lemma S_lo (hx : 0<x) : loS (x^2) ≤ S x := by
  rw [S,le_div_iff₀ hx]
  apply le_trans _ (sin_odd (n:=5) (by norm_num) hx.le)
  norm_num [loS,ts,term,Nat.factorial]
  exact le_of_eq (by ring)
lemma S_hi (hx : 0<x) : S x≤hiS (x^2) := by
  rw [S,div_le_iff₀ hx]
  apply le_trans (sin_even (n:=4) (by norm_num) hx.le)
  norm_num [hiS,ts,term,Nat.factorial]
  exact le_of_eq (by ring)
lemma cos_hi (hx : 0<x) : cos x≤hiC (x^2) := by
  apply le_trans (cos_even (n:=4) (by norm_num) hx.le)
  norm_num [hiC,tc,term,Nat.factorial]
  exact le_of_eq (by ring)
lemma V_hi (hx : 0<x) : V x≤hiV (x^2) := by
  rw [V,div_le_iff₀ (pow_pos hx _)]
  apply le_trans (sub_le_sub_left (cos_odd (n:=5) (by norm_num) hx.le) 1)
  norm_num [hiV,tc,term,Nat.factorial]
  exact le_of_eq (by ring)
lemma P_hi (hx : 0<x) : P x≤hiP (x^2) := by
  rw [P,div_le_iff₀ (pow_pos hx _)]
  apply le_trans (delta_band hx.le).2
  norm_num [hiP,approx,ts,tc,term,Nat.factorial]
  exact le_of_eq (by ring)

end PL01.Family.Relative.Threshold
