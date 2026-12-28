import Papers.RillScale
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma sum_fee : D.J=len D.z^2+D.ℓ+D.ℓ₂+((W:ℝ*)*D.B ⬝ D.e+D.C ⬝ D.e+(W:ℝ*)*D.C ⬝ D.f) := by
  apply lift_eq (u:=fun i => game (D.η i) (D.ε i))
    (v:=fun i => ‖(D.R i).z‖^2+(D.R i).slack+(D.R i).tail+
      (W*⟪(D.R i).B,(D.R i).e⟫+⟪(D.R i).C,(D.R i).e⟫+W*⟪(D.R i).C,(D.R i).f⟫))
  intro i
  rw [←(D.live i).price,tel (D.R i) (D.ref i).orth,Ref.bill,Ref.slopeB_zero]

lemma smallA : len D.e≤D.noise*len D.A :=
  lift_le (u:=fun i => ‖(D.R i).e‖) (v:=fun i => D.ε i*‖(D.R i).A‖) fun i => (D.live i).init
lemma smallB : len D.f≤D.noise*len D.B :=
  lift_le (u:=fun i => ‖(D.R i).f‖) (v:=fun i => D.ε i*‖(D.R i).B‖) fun i => (D.live i).next

lemma plain : 0≤D.ℓ :=
  lift_le (u:=fun _ => 0) (v:=fun i => (D.R i).slack) fun i => (D.ref i).fees _ _
lemma extra : 0≤D.ℓ₂ :=
  lift_le (u:=fun _ => 0) (v:=fun i => (D.R i).tail) fun i => (D.ref i).minor.gap_nn _
lemma cap : D.ℓ+D.ℓ₂≤(20000000:ℝ*)*D.coarse^2 :=
  lift_le (u:=fun i => (D.R i).slack+(D.R i).tail) (v:=fun i => 20000000*(D.R i).coarse^2)
    fun i => (D.ref i).bands
lemma upper : len D.z^2≤(K:ℝ*)+250000*D.rad^2 :=
  lift_le (u:=fun i => ‖(D.R i).z‖^2) (v:=fun i => K+250000*(D.R i).r^2)
    fun i => (D.ref i).z_cap

lemma e_lim : Lim (len D.e/D.S^2) := by
  apply (D.noise_scale.lim.mul D.first).of_nn (div_nonneg (len_nn _) (sq_nonneg _))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right D.smallA (sq_nonneg _)

lemma f_lim : Lim (len D.f/D.S^2) := by
  apply (D.noise_scale.lim.mul D.middle).of_nn (div_nonneg (len_nn _) (sq_nonneg _))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right D.smallB (sq_nonneg _)

lemma l_lim : Lim (D.ℓ/D.S^2) := by
  apply ((const 20000000).lim.mul (D.gross.pow 2)).of_nn (div_nonneg D.plain (sq_nonneg _))
  rw [div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right D.extra).trans D.cap) (sq_nonneg _)
lemma l₂_lim : Lim (D.ℓ₂/D.S^2) := by
  apply ((const 20000000).lim.mul (D.gross.pow 2)).of_nn (div_nonneg D.extra (sq_nonneg _))
  rw [div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left D.plain).trans D.cap) (sq_nonneg _)

lemma ca : D.C ⬝ D.A= -(D.C ⬝ D.e) := by
  have he : D.C ⬝ D.gen=0 := lift_eq (u:=fun i => ⟪(D.R i).C,(D.R i).gen⟫)
    (v:=fun _ => 0) fun i => (D.ref i).ca
  rw [D.gen_eq,add_dot] at he
  exact eq_neg_of_add_eq_zero_left he
lemma cb : D.C ⬝ D.B= -(D.C ⬝ D.f) := by
  have he : D.C ⬝ (D.B+D.f)=0 := lift_eq (u:=fun i => ⟪(D.R i).C,(D.R i).readB⟫)
    (v:=fun _ => 0) fun i => (D.ref i).cb
  rw [add_dot] at he
  exact eq_neg_of_add_eq_zero_left he
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
