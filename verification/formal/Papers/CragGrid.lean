import Papers.CragStar
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Origin
variable (O : Origin S)

lemma keep (i : ℚ) (hj : j∈Ioo (0:ℚ) 1) : S.good (O.knot i j) := by
  have hm : (S.data.turn j).k≤Mean.level S.data.fee S.star :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) zero_le_two)).trans (bound hj)
  have h := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr S.stiff.le)
  have e : 0<S.ell-(S.strength*(S.data.turn j).k+O.ε)-(S.data.fee-(S.data.turn j).k) := by
    rw [O.pay]
    linarith only [h,O.slow,O.ep]
  have hh := raise_node S.valid S.anchor (turn_ok S.valid hj) e
  exact ⟨hh.1,fun he => (hh.2.ne he.symm).elim⟩

lemma ahead (i : ℚ) (hj : j∈Ioo (0:ℚ) 1) : S.ahead (O.knot i j) := by
  rw [Spec.ahead,O.cost,O.rad,Spec.diff,Spec.K,O.pay]
  have h := mul_le_mul_of_nonneg_left (bound (S:=S) hj) S.pos.le
  have hs := O.slow
  unfold Mean.level at *
  linarith only [h,hs,O.ep]

lemma stiffness (i : ℚ) (hj : j∈Ioo (0:ℚ) 1) :
    κ*(O.d-O.d*j)≤(O.knot i j).slope := by
  have h := S.valid.rate j hj
  have hc : (j:ℝ)<1 := by exact_mod_cast hj.2
  rw [←O.eq] at h
  have hu : 0≤(S.data.turn j).b :=
    le_trans (mul_nonneg (mul_nonneg kp.le (sq_nonneg O.d)) (sub_nonneg.mpr hc.le)) h
  apply le_of_mul_le_mul_right _ O.dp
  rw [O.slope]
  linarith only [h,mul_le_mul_of_nonneg_right S.stiff.le hu]

lemma positive (i : ℚ) (hj : j∈Ioo (0:ℚ) 1) : 0<(O.knot i j).slope := by
  have hh : (j:ℝ)<1 := by exact_mod_cast hj.2
  exact lt_of_lt_of_le (mul_pos kp (sub_pos.mpr (mul_lt_of_lt_one_right O.dp hh))) (O.stiffness i hj)

lemma reserve (hi : 0< i) (hj : j∈Ioo (0:ℚ) 1) : S.reserve (O.knot i j) := by
  rw [Spec.reserve,O.rad,O.cost,O.position,←mul_assoc,O.slope,Spec.diff,sub_zero]
  have h := mul_le_mul_of_nonneg_left (S.valid.tip j hj) S.pos.le
  have e : 0≤S.strength*(S.data.turn j).b := by rw [←O.slope i j];exact mul_nonneg (O.positive i hj).le O.dp.le
  linarith only [h,O.ep,mul_nonneg e (show 0≤(i:ℝ) by exact_mod_cast hi.le)]

lemma lines (i : ℚ) (hj : j∈Ioo (0:ℚ) 1) (hv : v∈Ioo (0:ℚ) 1) :
    S.line (O.knot i j) (O.knot i v) := by
  rw [Spec.line,O.rad,O.rad,O.cost,O.cost,O.position,O.position,←mul_sub,←mul_assoc,O.slope,Spec.diff]
  have h := mul_le_mul_of_nonneg_left (S.valid.step j hj v hv) S.pos.le
  linarith only [h]
end Origin

end PL01.Family.Coin.Noise.OracleGame.Ladder
