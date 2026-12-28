import Papers.NoiseRatio
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

open Asymptotics
variable {ε V : ℝ → ℝ}

def benchmark (p e : ℝ) :=
  1-K*p+p^(5/3:ℝ)*H (e/p^(2/3:ℝ))

/-- The comparison is a consequence of the joint expansion along the noise
path. This hypothesis is explicit; the limiting program by itself does not
evaluate the noisy oracle game. -/
def JointAlong (V ε : ℝ → ℝ) : Prop :=
  (fun p => V p-benchmark p (ε p)) =o[𝓝[>] (0:ℝ)] (fun p => p^(5/3:ℝ)+p*ε p)

lemma power_split {p : ℝ} (hp : 0<p) (e : ℝ) :
    e/√p/p^(1/6:ℝ)=e/p^(2/3:ℝ) ∧
    p^(5/3:ℝ)/p^(3/2:ℝ)=p^(1/6:ℝ) ∧ p*e/p^(3/2:ℝ)=e/√p := by
  rw [Real.sqrt_eq_rpow,div_div,← Real.rpow_add hp,← Real.rpow_sub hp,
    show p^(3/2:ℝ)=p*p^(1/2:ℝ) by rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one],
    mul_div_mul_left _ _ hp.ne']
  norm_num

lemma model_limit (hn : ∀ᶠ p in 𝓝[>] (0:ℝ),0≤ε p)
    (ht : Tendsto (fun p => ε p/√p) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun p => (benchmark p (ε p)-(1-K*p))/p^(3/2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (b*slope)) := by
  have he : ∀ᶠ p in 𝓝[>] (0:ℝ),0≤ε p/√p :=
    hn.mono fun _ hp => div_nonneg hp (sqrt_nonneg _)
  apply (scale_limit he ht).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨h1,h2,_⟩ := power_split (mem_Ioi.mp hp) (ε p)
  rw [h1,benchmark,add_sub_cancel_left,mul_div_right_comm,h2]

lemma noisy_limit (hn : ∀ᶠ p in 𝓝[>] (0:ℝ),0≤ε p)
    (ht : Tendsto (fun p => ε p/√p) (𝓝[>] (0:ℝ)) (𝓝 b)) (hj : JointAlong V ε) :
    Tendsto (fun p => (V p-(1-K*p))/p^(3/2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (b*slope)) := by
  have h : Tendsto (fun p => (p^(5/3:ℝ)+p*ε p)/p^(3/2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (0+b)) := by
    apply ((zero_power (show (0:ℝ)<1/6 by norm_num)).add ht).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨_,h2,h3⟩ := power_split (mem_Ioi.mp hp) (ε p)
    rw [add_div,h2,h3]
  unfold JointAlong at hj
  have hh := (hj.tendsto_div_nhds_zero.mul h).add (model_limit hn ht)
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,hn] with p hp he
  have h1 := mem_Ioi.mp hp
  have h2 : 0<p^(5/3:ℝ)+p*ε p := by positivity
  rw [← mul_div_assoc,div_mul_cancel₀ _ h2.ne',← add_div,sub_add_sub_cancel]

theorem compare (hn : ∀ᶠ p in 𝓝[>] (0:ℝ),0≤ε p)
    (ht : Tendsto (fun p => ε p/√p) (𝓝[>] (0:ℝ)) (𝓝 b)) (hj : JointAlong V ε) :
    Tendsto (fun p => (Fixed.Core.Steps.detValue p 2-V p)/p^(3/2:ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (2*m-b*slope)) := by
  apply (deterministic_limit.sub (noisy_limit hn ht hj)).congr'
  filter_upwards with p
  rw [← sub_div,sub_sub_sub_cancel_right]

end PL01.Family.Coin.Noise
