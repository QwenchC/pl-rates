import Papers.ZephyrLocate
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

lemma peakQ : objective peak∈Ioo (653277882288194379/10^18) (653277882288194386/10^18) := by
  have hl : ratio Beta.lowPin.val∈Ioo (0:ℝ) 1 := ⟨ratio_pos Beta.xlo,ratio_lt _⟩
  have hh : ratio Beta.highPin.val∈Ioo (0:ℝ) 1 := ⟨ratio_pos Beta.xhi,ratio_lt _⟩
  exact ⟨Beta.q_right.trans (Slate.decreasing peak_inner hh (ratio_mono peak_pos.le Beta.window.2)),
    (Slate.decreasing hl peak_inner (ratio_mono Beta.xlo.le Beta.window.1)).trans Beta.q_left⟩

lemma peakRoot : Profile.root peak∈Ioo (908440243737175858/10^18) (908440243737175862/10^18) := by
  have hl : ratio Beta.lowPin.val∈Ioo (0:ℝ) 1 := ⟨ratio_pos Beta.xlo,ratio_lt _⟩
  have hh : ratio Beta.highPin.val∈Ioo (0:ℝ) 1 := ⟨ratio_pos Beta.xhi,ratio_lt _⟩
  exact ⟨Beta.root_right.trans (baseline_decreasing peak_inner hh (ratio_mono peak_pos.le Beta.window.2)),
    (baseline_decreasing hl peak_inner (ratio_mono Beta.xlo.le Beta.window.1)).trans Beta.root_left⟩

theorem gain_digits : gain peak∈Ioo (407926582554972/10^16) (407926582554973/10^16) := by
  have hz := Profile.pos (Ioo_subset_Ico_self peak_inner)
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤908440243737175858/10^18) peakRoot.1.le 4
  have hh := pow_le_pow_left₀ hz.le peakRoot.2.le 4
  rw [gain,Profile.gain,mem_Ioo]
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ (by positivity : 0<Profile.root peak^4)]
    exact peakQ.2.trans_le ((by norm_num : (653277882288194386:ℝ)/10^18≤
      (1-407926582554972/10^16)*(908440243737175858/10^18)^4).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num)))
  rw [sub_lt_comm,lt_div_iff₀ (by positivity : 0<Profile.root peak^4)]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans
    (by norm_num : (1-407926582554973/10^16:ℝ)*(908440243737175862/10^18)^4≤
      653277882288194379/10^18)) peakQ.1

end PL01.Family.TwoQuery.Slate.Profit
