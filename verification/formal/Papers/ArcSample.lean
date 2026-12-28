import Papers.MomentApprox
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

open ScalePath
variable {p ℓ : ℝ}

structure Sample (e : ℝ) where
  p : ℝ
  ℓ : ℝ
  h : ℝ
  b : ℝ
  d : ℝ
  κ' : Param
  H : Interior p ℓ
  negative : ℓ<0
  best : Best p ℓ e h
  O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e

lemma sample_for (H : Interior p ℓ) (hl : ℓ<0) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ T : Sample e,T.p=p ∧ T.ℓ=ℓ ∧ T.h=h := by
  obtain ⟨κ,b,d,⟨O⟩⟩ := ScalePath.optimal H he he' B
  exact ⟨⟨p,ℓ,h,b,d,κ,H,hl,B,O⟩,rfl,rfl,rfl⟩

namespace Sample
variable (T : Sample e)
lemma pos : 0<(param T.H).m :=
  div_pos (neg_pos.mpr T.negative) (sub_pos.mpr (T.H.hl'.trans T.H.hp'))
lemma angle : T.O.C.sumAng=arccos e := by
  conv_rhs => rw [← T.O.angle]
  exact (arccos_cos T.O.range.1.le (Region.lt T.O.range).le).symm
lemma strict : T.O.Xi<C (arccos e)^2 := by rw [← T.angle];exact T.O.Xi_upper T.pos
lemma arc : Wing (arccos e) T.O.ref T.κ' := by rw [← T.angle];exact T.O.wing T.pos

lemma upper_rate : amplitude T.p T.ℓ T.h e ≤ 1-(1-e)*T.p := by
  have h := T.best.2 1
  rw [small_eq T.H.valid zero_le_one le_rfl T.O.he T.O.he'.le,left,one_mul,
    ← sq_amplitude T.H.valid T.O.he] at h
  exact (sq_le_sq₀ T.O.C.rpos.le (by
    linarith only [T.H.hp',mul_nonneg T.O.he T.H.hp.le])).mp h

lemma offset_small : 0≤T.O.C.z ∧ T.O.C.z≤(1-T.p)/sin (arccos e) := by
  rw [← T.angle]
  refine ⟨T.O.hz.le,(le_div_iff₀ T.O.spos).mpr ?_⟩
  have h1 := T.O.stat₃
  rw [T.O.k_eq] at h1
  have h2 := mul_le_mul_of_nonneg_right
    (show (param T.H).n ≤ 1 by rw [Param.n];exact sub_le_self _ T.pos.le)
    (show 0≤amplitude T.p T.ℓ T.h e-e by
      rw [← T.O.e_end]
      exact (mul_pos T.O.L.pos T.O.β_pos).le)
  have h3 := mul_nonneg (mul_pos T.pos (sub_pos.mpr T.O.short)).le (mul_pos T.O.spos T.O.hz).le
  change T.O.C.z*T.O.σ≤_
  linarith only [h1,h2,h3,T.upper_rate,mul_nonneg T.O.he (sub_nonneg.mpr T.H.hp'.le)]


end Sample
end PL01.Family.Relative.Threshold
