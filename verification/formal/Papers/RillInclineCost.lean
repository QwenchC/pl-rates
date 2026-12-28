import Papers.RillIncline
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma advance : D.feeAt (D.site (bend 0)) D.ext ≤ D.bFee (bend 0)+D.P ⬝ D.V := by
  have h := D.fee_change (D.site (bend 0)) D.xb D.ext
  have he : D.spot (D.site (bend 0))-D.spot D.ext=D.V-D.P := by
    rw [V,←sub_add_eq_sub_sub,←D.gapP]
    abel
  rw [he,D.slope_b,show D.B-D.slope D.ext= -D.P by rw [P,neg_sub],
    show -D.P ⬝ (D.V-D.P)= -(D.P ⬝ (D.V-D.P)) by
      have h₀ : -D.P=(0:D.Vector)-D.P := by simp
      rw [h₀,dot_sub,show (0:D.Vector) ⬝ (D.V-D.P)=0 from
        lift_eq (u:=fun i => ⟪(0:D.Space i),(D.V-D.P) i⟫) (v:=fun _ => 0)
          fun _ => inner_zero_left _,zero_sub],sub_dot] at h
  rw [bFee]
  linarith only [h,D.fee_nn D.ext D.xb,dot_nn D.P]

lemma tax_nn : 0≤D.rayTax 1 := by
  have h : 0≤D.fade := div_nonneg
    (lift_le (u:=fun _ => 0) fun i => mul_nonneg (D.ref i).δp.le (sqrt_nonneg _)) (sq_nonneg _)
  rw [rayTax,Hyperreal.coe_one,div_one]
  exact mul_nonneg (Hyperreal.coe_nonneg.mpr wp.le) h

variable {D : Batch}
namespace Beam
variable (F : D.Beam 0 1)
def rotate := F.drift+D.rayTax 1 ◂ D.V

lemma rotate_lim : Lim (len F.rotate) :=
  (F.motion_lim D.anchor).plus_vec (((D.taxLimit zero_lt_one).lim).scale_vec D.V_lim)

lemma stepP : -(D.z ⬝ D.P) ≤ D.S^2*F.second+D.S*(F.rotate ⬝ D.P) := by
  have h := F.wall D.ext
  have hs := mul_le_mul_of_nonneg_left D.advance (mul_nonneg D.tax_nn D.Spos.le)
  have he : D.S^2*F.second =
      F.ray ⬝ D.B+D.rayTax 1*D.S*D.bFee (bend 0)-D.mark 0 1 := by
    rw [second,charge,rate]
    have := D.Spos
    field_simp
    ring
  have hz : D.S*(F.rotate ⬝ D.P)=F.ray ⬝ D.P-D.z ⬝ D.P+D.S*D.rayTax 1*(D.P ⬝ D.V) := by
    rw [rotate,dot_add,F.drift_eq,dot_vec,dot_sym D.V,mul_add,mul_div_cancel₀ _ D.Spos.ne']
    ring
  rw [he,hz,P]
  rw [P] at hs
  simp only [dot_sub,sub_dot] at hs ⊢
  linarith only [h,hs]

lemma halfP :
    -(D.z ⬝ D.P)≤len D.P^2/2+D.S^2*(F.second+len F.rotate^2/2) := by
  linarith only [F.stepP,sq_nonneg (len D.P-D.S*len F.rotate),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dot_le F.rotate D.P)) D.Spos.le]
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
