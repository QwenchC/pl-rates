import Papers.RillEnergy
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

@[simp, norm_cast] lemma coe_pow (x : ℝ) (n : ℕ) : ((x^n:ℝ):ℝ*)=(x:ℝ*)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Hyperreal.coe_mul,ih,pow_succ]

namespace Batch
variable {D : Batch} (F : D.Beam r v)

namespace Beam

def drift := D.S⁻¹ ◂ (F.ray-D.z)
def rate (U : D.Vector) := (F.ray ⬝ U-M)/D.S^2
def tally := (a:ℝ*)*F.rate D.A+F.rate D.B+(a:ℝ*)*F.rate D.C
def charge (U : D.Vector) (s : ℝ*) :=
  F.rate U+D.rayTax v*(s/D.S)-(D.mark r v-M)/D.S^2

lemma drift_eq (U : D.Vector) :
    F.drift ⬝ U=(F.ray ⬝ U-D.z ⬝ U)/D.S := by
  rw [drift,dot_vec,dot_sub,inv_mul_eq_div]

lemma motion : len F.drift^2=
    (len F.ray^2+len D.z^2-2*F.ray ⬝ D.z)/D.S^2 := by
  rw [←dot_sq,drift,dot_vec,vec_dot,dot_sq,norm_sub]
  ring

lemma basis :
    F.ray ⬝ D.z=(K:ℝ*)+F.tally*D.S^2 := by
  have hp := D.Spos
  rw [D.z_eq,D.mid_eq,add_dot,add_dot,smul_right,smul_right,tally,rate,rate,rate,
    K,M,W]
  push_cast
  field_simp
  ring

lemma step :
    2*F.tally+len F.drift^2≤(len D.z^2-K)/D.S^2+K*((D.energy r-1)/D.S^2) := by
  rw [F.motion,F.basis]
  have := D.Spos
  field_simp
  linarith only [F.speed]

lemma limit :
    2*F.tally+len F.drift^2≤250000*(D.rad^2/D.S^2)+K*((D.energy r-1)/D.S^2) := by
  refine F.step.trans (add_le_add ?_ le_rfl)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [D.upper]) (sq_nonneg _)

lemma wall_nn (Y : D.Vector) :
    0≤F.charge (D.slope Y) (D.feeAt (D.site (bend r)) Y) := by
  rw [charge,rate]
  have := D.Spos
  field_simp
  linarith only [F.wall Y]

lemma output_nn {Y : D.Vector} (h : D.hold Y) :
    0≤F.charge Y (D.gapAt (D.site (bend r)) Y) := by
  rw [charge,rate]
  have := D.Spos
  field_simp
  linarith only [F.output Y h]
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
