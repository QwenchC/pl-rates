import Papers.NoiseCurvePay
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {P : Curve}

namespace Curve

lemma start_ideal (v : ℚ) (c : ℝ) : (ideal c).bend v=start S (1-a) v := by
  simp only [Plan.bend,ideal,start,floor,mul_pow,sq_sqrt spos.le,Row.mk.injEq,β]
  refine ⟨by ring,by ring,by ring,trivial⟩

theorem initial_of_curve (F : P.Pays S c u₀ x₀)
    (he : ∀ w∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,0≤P.wall (1-a) w y) :
    c≤ threshold := by
  let Q := { ideal c with row:=P.point S }
  have Z := ideal_ok (c:=0) le_rfl (by simp only [bill,zero_mul];exact div_nonneg (mul_nonneg (sub_nonneg.mpr au.le) spos.le) (by norm_num))
  have hQ : Valid c Q := by
    refine ⟨Z.cost,Z.extra,Z.root,Z.bound,?_,
      fun i h => F.good.point_pos spos h,fun i hi => F.target hi,
      fun i hi j hj => F.good.ordinary spos hi hj,?_,Z.rad,Z.rate,Z.tip,Z.step,Z.floor,?_⟩
    · simp only [Q,ideal,mul_pow,← mul_add,unit,mul_one,le_refl]
    · intro j hj
      have h : Q.far=⟨S*(1-a),0,0,0⟩ := by simp [Q,Plan.far,ideal,mul_comm]
      rw [h]
      exact F.good.far spos hj (sub_nonneg.mpr au.le) (fun w hw => he w hw _ ⟨le_rfl,zero_le_one⟩)
    intro v hv j hj
    have e : Q.bend v=start S (1-a) v := start_ideal v c
    have hn := ideal_floor c v
    rw [start_ideal] at hn
    have h : 0≤floor (1-a) v := nonneg_of_mul_nonneg_right hn spos
    rw [e]
    exact F.good.source spos hj h (fun w hw =>
      he w hw _ ⟨by exact_mod_cast hv.1.le,by exact_mod_cast hv.2.le⟩)
  apply (initial_interval F.cp).mp
  apply le_antisymm (H_le F.cp)
  exact (show score c Q=C+c*B from ideal_value c).symm.trans_le (score_le hQ F.cp)
end Curve

end PL01.Family.Coin.Noise
