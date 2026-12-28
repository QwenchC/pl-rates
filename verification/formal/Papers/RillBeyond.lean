import Papers.RillInclineCost
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma slip : (1-D.root)*a*D.gen ⬝ D.P≤ -8*len D.P^2 := by
  have h := D.P_bound
  rw [D.delta_dot,mul_assoc] at h
  have hn : (a:ℝ*)*D.gen ⬝ D.P≤0 :=
    nonpos_of_mul_nonpos_right (by linarith only [h,sq_nonneg (len D.P)]) D.rootP
  have hu : D.root≤1/9 := by
    have he := D.rootN.lt (const (1/9)) (by norm_num)
    push_cast at he
    exact he.le
  linarith only [mul_le_mul_of_nonpos_right hu hn,h]

lemma capP :
    D.root*D.S*D.tilt ≤ D.ℓ₂-D.root*a*D.B ⬝ D.e-(a:ℝ*)*D.e ⬝ D.P-
      9*len D.P^2-D.z ⬝ D.P+(1+(a:ℝ*))*D.C ⬝ D.P := by
  have h := D.gap_nn D.surface D.ext
  rw [D.gap_change D.ext D.xb,D.slope_b,D.gapP,D.lr₂,dot_sub,
    add_dot,add_dot,dot_sym D.C D.delta,dot_sym D.B D.delta,
    D.delta_dot,D.delta_dot,dot_sym D.gen D.C,D.origin,dot_sym D.gen D.B,D.gen_eq,
    add_dot] at h
  have h₁ := D.fee_change D.ext D.ext D.xb
  rw [D.fee_self,D.slope_b,←show D.P=D.slope D.ext-D.B from rfl,
    D.gapP,add_dot,dot_sq,dot_sym D.P D.delta,D.delta_dot] at h₁
  have h₂ := D.slip
  rw [D.gen_eq,dot_add] at h₁ h₂
  have he : D.S*D.tilt=(a:ℝ*)*D.B ⬝ D.A := mul_div_cancel₀ _ D.Spos.ne'
  rw [mul_assoc D.root D.S,he,D.z_eq,D.mid_eq,dot_add,dot_add,smul_left,smul_left]
  linarith only [h,h₁,h₂,D.fee_nn D.xb D.ext]

lemma costP :
    (1+(a:ℝ*))*D.C ⬝ D.P≤7*len D.P^2+(1+(a:ℝ*))*budget referenceCost*D.rad^2 := by
  have h : (1+(a:ℝ*))*(1/2+(W:ℝ*))≤7 := by
    have ha : (a:ℝ*)≤1 := (Hyperreal.coe_le_coe.mpr au.le)
    have hw : (W:ℝ*)≤3 := (Hyperreal.coe_le_coe.mpr Wu)
    exact (mul_le_mul (by linarith : 1+(a:ℝ*)≤2) (by linarith : 1/2+(W:ℝ*)≤7/2)
      (by have := Hyperreal.coe_pos.mpr wp; positivity) (by norm_num)).trans (by norm_num)
  have hp : 0≤1+(a:ℝ*) := by have := Hyperreal.coe_pos.mpr ap; positivity
  linarith only [mul_le_mul_of_nonneg_left D.P_C hp,mul_le_mul_of_nonneg_right h (sq_nonneg (len D.P))]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
