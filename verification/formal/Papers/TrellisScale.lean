import Papers.TrellisMoments
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}
open Turn
variable {δ f t u v w r h : ℝ} {a b d F T U V W R : Cell} {g : Turn.Angle}

namespace Turn.Angle
variable (s : g.Fit d F δ f)
include s
lemma Fit.segment (hx : x ∈ Icc 0 (g.arc δ f)) :
    0 < C (δ*f) x ∧ 0 ≤ S (δ*f) x ∧
      C (δ*f) (g.arc δ f) ≤ C (δ*f) x ∧ S (δ*f) x ≤ S (δ*f) (g.arc δ f) := by
  have hp := mul_pos s.hp s.fp
  have hl := mul_nonneg hp.le hx.1
  have ht := mul_le_mul_of_nonneg_left hx.2 hp.le
  have hu := (g.range s.good s.hp s.fp).2
  have hv := ht.trans_lt hu
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos,hl],hv⟩,
    ?_,Real.cos_le_cos_of_nonneg_of_le_pi hl (by linarith only [hu,Real.pi_pos]) ht,?_⟩
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [wave_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hl (by linarith only [hv,Real.pi_pos])
  apply le_of_mul_le_mul_left _ hp
  rw [wave_mul,wave_mul]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hl,Real.pi_pos]) hu.le ht

lemma Fit.speed (ht : 0 ≤ t) (hv : 0 < rot δ f 1 (-(f^2)*t) (g.arc δ f))
    (hx : x ∈ Icc 0 (g.arc δ f)) : 0 < rot δ f 1 (-(f^2)*t) x := by
  have hn := s.segment hx
  apply hv.trans_le
  unfold rot
  apply add_le_add (mul_le_mul_of_nonneg_left hn.2.2.1 zero_le_one)
  exact mul_le_mul_of_nonpos_left hn.2.2.2
    (mul_nonpos_of_nonneg_of_nonpos s.hp.le (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg f)) ht))
end Turn.Angle

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
