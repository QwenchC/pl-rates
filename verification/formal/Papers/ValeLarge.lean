import Papers.ValeExact
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Ladder
variable {p ε η b c d q r s t x y z u v w : ℝ}

lemma distant (hy : y< slope) :
    ∃ z>1,∀ᶠ ε in 𝓝[>] (0:ℝ),∀ η>0,z*η^2≤ε → y*ε≤K-game η ε := by
  have hc : ContinuousAt (fun z : ℝ => y*z) 1 := by fun_prop
  obtain ⟨z,hyz,hz⟩ := ((hc.eventually (gt_mem_nhds (show y*1< slope by simpa using hy))).filter_mono
    nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num))).exists
  obtain ⟨w,h₁,h₂⟩ := exists_between hz.1
  have hp := zero_lt_one.trans hz.1
  have ht : Tendsto (fun ε : ℝ => √(ε/z)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hu : ContinuousAt (fun ε : ℝ => √(ε/z)) 0 := by fun_prop
      simpa only [zero_div,sqrt_zero] using hu.continuousWithinAt (s:=Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact sqrt_pos.mpr (div_pos (mem_Ioi.mp he) hp)
  refine ⟨z,hz.1,?_⟩
  filter_upwards [ht.eventually (Deck.distant_gain (sub_pos.mpr h₁) hyz),self_mem_nhdsWithin]
    with ε hh he η hη h
  have hu := mem_Ioi.mp he
  have hr : η≤√(ε/z) := Real.le_sqrt_of_sq_le ((le_div_iff₀' hp).mpr h)
  have hl : (1+(w-1))*√(ε/z)^2<ε := by
    rw [sq_sqrt (by positivity),add_sub_cancel]
    exact (mul_lt_mul_of_pos_right h₂ (div_pos hu hp)).trans_eq (mul_div_cancel₀ _ hp.ne')
  have hv := hh η ⟨hη,hr⟩ ε hl
  rwa [sq_sqrt (by positivity),mul_assoc,mul_div_cancel₀ _ hp.ne'] at hv

lemma large (hq : 0<q) :
    ∃ d>0,∀ᶠ ε in 𝓝[>] (0:ℝ),∀ η>0,d*η^2≤ε →
      Micro.test η ε-q*(η^2+ε)≤K-game η ε := by
  obtain ⟨z,hz,h⟩ := distant (show slope-q/2< slope by linarith)
  have hh := asymptotic_slope.eventually (gt_mem_nhds (show slope< slope+q/2 by linarith))
  obtain ⟨d,hd⟩ := eventually_atTop.1 hh
  have hp : 0< max d z := (zero_lt_one.trans hz).trans_le (le_max_right _ _)
  refine ⟨max d z,hp,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε he hε η hη hb
  have hv := (le_div_iff₀ (sq_pos_of_pos hη)).mpr hb
  have ht := hd (ε/η^2) ((le_max_left _ _).trans hv)
  have hn := div_pos (mem_Ioi.mp hε) (sq_pos_of_pos hη)
  have ha := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hn).mp ht).le (sq_nonneg η)
  rw [mul_left_comm (η^2),mul_div_cancel₀ _ (sq_pos_of_pos hη).ne'] at ha
  rw [Micro.test]
  linarith only [ha,mul_nonneg hq.le (sq_nonneg η),
    he η hη ((mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans hb)]

end PL01.Family.Coin.Noise.OracleGame
