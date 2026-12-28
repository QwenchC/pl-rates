import Papers.RillDual
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable {D : Batch} (F : D.Beam r v)

namespace Beam
variable (I : Tag)

lemma induce :
    0≤I.idx*F.sA+F.sB+(D.principal I+a*D.cp₁ I+F.wP I) := by
  have h := F.bounded (D.safe r)
  have he := ((D.taxLimit F.pos).lim.small (D.transfer_input I r))
  have hh := ((((one.sub (const I.t)).mul h.1.near).add
    ((const I.t).mul h.2.1.near)).add ((const I.t).mul (F.actualP I))).plus he
  have hv := F.wall_nn (D.site I)
  rw [D.at_tag,D.moves,charge,rate,add_dot,smul_right,smul_right,add_dot,
    Hyperreal.coe_sub,Hyperreal.coe_one] at hv
  have hy := hh.nn (by
    rw [first,second,charge,charge,rate,rate]
    linear_combination hv)
  rw [I.ratio] at hy
  apply nonneg_of_mul_nonneg_right _ I.pos
  rw [sA,sB]
  linarith only [hy]

lemma produce : 0≤F.sC+(D.bq I+a*D.cq I+F.wQ I) := by
  have h := F.bounded (D.safe r)
  have he := ((D.taxLimit F.pos).lim.small (D.transfer I r))
  have hv := F.output_nn (D.planes I)
  rw [charge,rate] at hv
  refine ((h.2.2.1.near.add (F.actualQ I)).plus he).nn ?_
  rw [third,charge,rate,dev,sub_dot]
  linear_combination hv

lemma before_square :
    a*D.bias I ≤ D.principal I+I.idx*F.sA+F.sB+(F.sC+a*D.ell₂)/W+
      F.wP I+F.wQ I/W-a*D.product I-a*D.qSq I/(2*W) := by
  have ha := ap
  have hw := wp
  have e : a*W=1+a := aW
  have h : (1+a)*(D.cp₁ I+D.product I+D.bias I)≤
      F.sC+a*D.ell₂+F.wQ I-a*D.qSq I/2 := by
    linarith only [F.produce I,mul_le_mul_of_nonneg_left (D.compare_q I) ha.le,
      congrArg ((1+a)*·) (D.reading_orth I)]
  have h₀ := F.induce I
  rw [←e] at h
  apply le_of_mul_le_mul_left _ hw
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left h₀ hw.le]
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
