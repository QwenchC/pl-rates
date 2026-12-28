import Papers.RillUpper
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

def test (η ε : ℝ) := η^2*H (ε/η^2)

def excess (η ε q : ℝ) := test η ε+q*(η^2+ε)<K-game η ε

lemma test_nn (he : 0≤ε) (η : ℝ) : 0≤ test η ε := by
  have ht := div_nonneg he (sq_nonneg η)
  have hs := slope_lo
  have hc : 0<Noise.C := by have := lp; have := rpos; unfold Noise.C; positivity
  have hu : 0<Noise.slope := lt_trans (by norm_num) hs
  exact mul_nonneg (sq_nonneg _) ((add_nonneg hc.le (mul_nonneg ht hu.le)).trans (lower ht))

lemma bad_world (hη : η∈Ioc (0:ℝ) (1/10^15)) (he : ε∈Icc (0:ℝ) (1/10^15))
    (hq : 0<q) (hh : excess η ε q) : Nonempty (World η ε) := by
  have hp := hη.1
  have h₁ : η≤1 := hη.2.trans (by norm_num)
  have h₂ := pow_le_of_le_one hp.le h₁ (by decide : (2:ℕ)≠0)
  have h₃ := pow_le_of_le_one hp.le h₁ (by decide : (3:ℕ)≠0)
  have h₀ : game η ε≤K := by
    rw [excess] at hh
    linarith only [hh,test_nn he.1 η,mul_nonneg hq.le (add_nonneg (sq_nonneg η) he.1)]
  apply represented hp he.1 _ _ h₀
  · rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [h₂,hη.2,he.2]⟩
  rw [game,div_le_iff₀ (by positivity),mul_pow,sq_sqrt hp.le] at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_right Ku (show 0≤η^2*η by positivity),h₃,hη.2]

structure Failure where
  η : ℕ → ℝ
  ε : ℕ → ℝ
  Wd : ∀ n,World (η n) (ε n)
  small : Near (ofSeq η) 0
  tiny : Near (ofSeq ε) 0
  tol : ℝ
  pos : 0< tol
  bad : ∀ n,excess (η n) (ε n) tol

theorem failure (hq : 0<q)
    (h : ∀ b>0,∃ η∈Ioc (0:ℝ) b,∃ ε∈Icc (0:ℝ) b,excess η ε q) :
    Nonempty Failure := by
  let b := fun n : ℕ => (1/(n+1:ℝ))/10^15
  have hb (n : ℕ) : 0<b n := by unfold b;positivity
  have ht : Tendsto b atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const ((10:ℝ)^15)
  have hi (i : ℕ) : b i≤1/10^15 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_one (by positivity)];simp
  choose η hη ε he hu using fun n => h (b n) (hb n)
  have hn (i : ℕ) := bad_world (η:=η i) (ε:=ε i)
    ⟨(hη i).1,(hη i).2.trans (hi i)⟩ ⟨(he i).1,(he i).2.trans (hi i)⟩ hq (hu i)
  refine ⟨η,ε,fun i => Classical.choice (hn i),?_,?_,q,hq,hu⟩
  · exact at_net (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => (hη i).1.le) (fun i => (hη i).2))
  exact at_net (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => (he i).1) (fun i => (he i).2))

end PL01.Family.Coin.Noise.OracleGame.Micro
