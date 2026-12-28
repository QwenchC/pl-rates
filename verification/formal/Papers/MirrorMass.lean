import Papers.MirrorGate
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma mass_pos (ht : t∈B.arcSet) (hr : B.S B.z<1) (hc : B.S B.z<c) :
    0< mass B c t := by
  have hp := (room ht hr).rv_pos
  have hq := (room (neg_mem ht) hr).rv_pos
  refine div_pos ?_ (mul_pos (B.s_pos.trans hc) B.vp')
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,neg_neg]
    rw [← h] at hq hp
    simp only [neg_neg] at hq
    exact add_pos_of_nonneg_of_pos (mul_nonneg (B.run.nn _ B.first_mem).1 hq.le)
      (mul_pos B.s_pos hp)
  exact add_pos_of_pos_of_nonneg
    (mul_pos (B.run.strict _ ⟨h,ht.2⟩).1 hq)
    (mul_nonneg (B.run.nn _ (neg_mem ht)).1 hp.le)

lemma end_pos (hr : B.S B.z<1) (hc : B.S B.z<c) (hu : 0<u) :
    0<base B c (constant B c u) B.z := by
  rw [base_end]
  have a := room B.last_mem hr
  exact div_pos (mul_pos (mul_pos (mass_pos B.last_mem hr hc)
    (sub_pos.mpr hc)) (sub_pos.mpr a.angle))
    (add_pos a.rv_pos (mul_pos B.s_pos hu))

end PL01.Family.PG.Transfer.Seed.Mirror
