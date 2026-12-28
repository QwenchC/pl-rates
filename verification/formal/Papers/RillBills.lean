import Papers.RillSurface
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)
variable (I : Tag)

def aFee := D.feeAt (D.site I) 0
def bFee := D.feeAt (D.site I) D.xb
def cFee := D.gapAt (D.site I) D.C
def loss := D.feeAt 0 (D.site I)/(I.t:ℝ*)

lemma lr : D.feeAt 0 D.xb=D.ℓ := rfl
lemma lr₂ : D.gapAt D.xb D.C=D.ℓ₂ := rfl
lemma diff : D.spot (D.site I)-D.A=D.back I := rfl

lemma aFee_nn : 0≤D.aFee I := D.fee_nn _ _
lemma bFee_nn : 0≤D.bFee I := D.fee_nn _ _
lemma cFee_nn : 0≤D.cFee I := D.gap_nn D.surface _
lemma loss_nn : 0≤D.loss I := div_nonneg (D.fee_nn _ _) (Hyperreal.coe_pos.mpr I.pos).le
lemma mul_loss : (I.t:ℝ*)*D.loss I=D.feeAt 0 (D.site I) :=
  mul_div_cancel₀ _ (Hyperreal.coe_pos.mpr I.pos).ne'

lemma pair_b : D.bFee I-D.aFee I = D.ℓ+(D.B-D.A) ⬝ D.back I := by
  rw [bFee,aFee,D.fee_change,D.lr,D.slope_b,D.slope_a,D.spot_a,D.diff]

lemma compare (x : D.Vector) : D.feeAt x (D.site I)=
    (1-(I.t:ℝ*))*D.feeAt x 0+I.t*D.feeAt x D.xb+
    I.t*(D.loss I-D.ℓ+D.pert I ⬝ (D.spot x-D.A)) := by
  have h₀ := D.fee_change x (D.site I) 0
  have h₁ := D.fee_change x D.xb 0
  rw [D.slope_b,D.slope_a,D.spot_a,D.lr,dot_sub] at h₁
  rw [D.at_tag,D.moves,D.slope_a,D.spot_a,←D.mul_loss,dot_sub,dot_add,smul_left,
    smul_left,dot_add,Hyperreal.coe_sub,Hyperreal.coe_one] at h₀
  linear_combination h₀-(I.t:ℝ*)*h₁

lemma own : D.ℓ=D.loss I+(I.idx:ℝ*)*D.aFee I+D.bFee I+D.pert I ⬝ D.back I := by
  have h := D.compare I (D.site I)
  rw [D.fee_self,D.diff] at h
  have e : 1-(I.t:ℝ*)=(I.idx:ℝ*)*I.t := by exact_mod_cast I.ratio
  rw [e] at h
  apply mul_left_cancel₀ (Hyperreal.coe_pos.mpr I.pos).ne'
  rw [aFee,bFee]
  linear_combination h

lemma cross (J : Tag) :
    D.loss I-D.loss J ≥ (D.pert J-D.pert I) ⬝ D.back J+
    ((J.idx:ℝ*)-I.idx)*D.aFee J := by
  have h := D.fee_nn (D.site J) (D.site I)
  rw [D.compare,D.diff,D.own J] at h
  have e : 1-(I.t:ℝ*)=(I.idx:ℝ*)*I.t := by exact_mod_cast I.ratio
  rw [e,←show D.aFee J=D.feeAt (D.site J) 0 from rfl,
    ←show D.bFee J=D.feeAt (D.site J) D.xb from rfl] at h
  apply le_of_mul_le_mul_left _ (Hyperreal.coe_pos.mpr I.pos)
  rw [dot_sub]
  linarith only [h]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
