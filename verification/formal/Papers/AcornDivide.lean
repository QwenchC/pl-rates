import Papers.AcornTruncate
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {P Q R : Seven ℝ} {f g h : ℝ → ℝ} {x t : ℝ}

lemma at_origin (h : f =O[𝓝 (0:ℝ)] (fun t => t^7)) : f 0=0 := by
  obtain ⟨c,hc⟩ := isBigO_iff.mp h
  simpa using hc.self_of_nhds

lemma divide_small (hf : f =O[𝓝 (0:ℝ)] (fun t => t^7)) (hg : ContinuousAt g 0)
    (hn : g 0≠0) : (fun t => f t/g t) =O[𝓝 (0:ℝ)] (fun t => t^7) := by
  have hh := (hg.inv₀ hn).tendsto.isBigO_one ℝ
  exact (hf.mul hh).congr (fun _ => (div_eq_mul_inv ..).symm) (fun _ => mul_one _)

namespace Along
lemma of_error (h : (fun t => f t-P.eval t) =O[𝓝 (0:ℝ)] (fun t => t^7)) :
    Along f P :=
  ⟨sub_eq_zero.mp (by simpa using at_origin h),h⟩
lemma transport (H : Along f P) (he : (fun t => g t-f t) =O[𝓝 (0:ℝ)] (fun t => t^7)) :
    Along g P := of_error ((he.add H.2).congr (fun _ => by ring) (fun _ => rfl))
lemma same (H : Along f P) (K : Along g P) :
    (fun t => f t-g t) =O[𝓝 (0:ℝ)] (fun t => t^7) :=
  (H.2.sub K.2).congr (fun _ => by ring) (fun _ => rfl)
lemma div (H : Along f P) (K : Along g Q) (hn : Q.a0≠0) (h : P=Q.times R) :
    Along (fun t => f t/g t) R := by
  subst P
  have hf := H.same (K.mul (poly R))
  have hg := K.1.trans_ne hn
  apply of_error
  refine (divide_small hf K.continuous hg).congr' ?_ EventuallyEq.rfl
  filter_upwards [K.continuous.eventually_ne hg] with t ht
  rw [sub_div,mul_div_cancel_left₀ _ ht]

lemma root (H : Along f P) (hp : 0<R.a0) (h : P=R.times R) :
    Along (fun t => √(f t)) R := by
  subst P
  have hf := H.same ((poly R).mul (poly R))
  have hh : 0<f 0 := H.1.trans_gt (mul_pos hp hp)
  have h₁ : ContinuousAt (fun t => √(f t)+R.eval t) 0 :=
    H.continuous.sqrt.add R.eval_ct.continuousAt
  have h₂ : 0<√(f 0)+R.eval 0 := by rw [R.at_zero];exact add_pos (Real.sqrt_pos.mpr hh) hp
  apply of_error
  refine (divide_small hf h₁ h₂.ne').congr' ?_ EventuallyEq.rfl
  filter_upwards [h₁.eventually_ne h₂.ne',continuousAt_const.eventually_lt H.continuous hh]
    with t ht hs
  rw [div_eq_iff ht]
  nlinarith [Real.sq_sqrt hs.le]
end Along

end PL01.Family.TwoQuery.Slate.Expansion
