import Papers.ProfileGain
import Papers.NoiseDet
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Profile
variable {p z v t c q x y r : ℝ} {Q Z : ℝ → ℝ}

/-! Small-p behavior of the two-query deterministic value, without using the
branch verification of Paper III. The minimax value here is the supremum over
finite dimensions as in Paper VI. -/
open Coin.Noise
abbrev det (p : ℝ) := Coin.Fixed.Core.Steps.detValue p 2

lemma first_order :
    Tendsto (fun p => (det p-1)/p) (𝓝[>] (0:ℝ)) (𝓝 (-Coin.Noise.K)) := by
  have he := (deterministic_limit.mul (zero_power (by norm_num : (0:ℝ)<1/2))).sub_const Coin.Noise.K
  rw [mul_zero,zero_sub] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have h := mem_Ioi.mp hp
  rw [show p^(3/2:ℝ)=p*p^(1/2:ℝ) by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add h,Real.rpow_one]]
  unfold det
  field_simp
  ring

theorem gain_limit :
    Tendsto (fun p => gain det p/p) (𝓝[>] (0:ℝ)) (𝓝 (Coin.Noise.K-8)) := by
  have ht := (start.1.sub first_order).div start.2 one_ne_zero
  rw [div_one,show (-8:ℝ)- -Coin.Noise.K=Coin.Noise.K-8 by ring] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
  have h := hp.1
  have hz := Profile.pos (Ioo_subset_Ico_self hp)
  simp only [Pi.div_apply,gain]
  field_simp
  ring

theorem positive_small :
    ∀ᶠ p in 𝓝[>] (0:ℝ),det p < rate p 0 (bestStep p 0)^2 := by
  have h : 0<Coin.Noise.K-8 := by
    unfold Coin.Noise.K Coin.Noise.W
    nlinarith only [Coin.Noise.aa,Coin.Noise.ap]
  filter_upwards [gain_limit.eventually (lt_mem_nhds h),Ioo_mem_nhdsGT zero_lt_one] with p he hp
  have hz := Profile.pos (Ioo_subset_Ico_self hp)
  have hq : 0<gain det p := by simpa using (lt_div_iff₀ hp.1).mp he
  rw [gain,sub_pos,div_lt_one (by positivity : 0<root p^4)] at hq
  rwa [reference hp]

end PL01.Family.TwoQuery.Profile
