import Papers.MirrorGate
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma before (ht : t∈Icc (-B.z) 0) :
    n ℓ t*B.S t≤1-β+t*((β-ℓ)*B.v) := by
  have hs : Icc (-B.z) t ⊆ B.arcSet := Icc_subset_Icc_right (ht.2.trans B.run.hz.le)
  have hi : t∈B.arcSet := hs (right_mem_Icc.mpr ht.1)
  have hq : Q B.S B.F t≤Q B.S B.F (-B.z) := by
    apply neg_le_neg_iff.mp
    refine increase (u:=fun s => -Q B.S B.F s) ht.1 (fun _ h =>
      (B.run.dQ (B.run.inside_arc (hs h))).neg.continuousAt.continuousWithinAt) ?_
    intro s e
    have h := hs (Ioo_subset_Icc_self e)
    refine ⟨_,(B.run.dQ (B.run.inside_arc h)).neg,neg_nonneg.mpr ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (sub_pos.mpr B.run.hu).le (e.2.le.trans ht.2)) (B.run.nn _ h).1)
      (wpos (B.run.inside_arc h)).le
  rw [← B.first,← B.second]
  have hp := mul_le_mul_of_nonpos_left (B.run.end_P hi) ht.2
  rw [n]
  unfold Q at *
  unfold P at *
  linarith only [hp,hq]

end PL01.Family.PG.Transfer.Seed.Mirror
