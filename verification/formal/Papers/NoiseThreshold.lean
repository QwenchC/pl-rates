import Papers.NoiseCap
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma dist_bound (hc : 0≤c) (hd : c≤d) : dist (H c) (H d)≤B*dist c d := by
  have hh := strict.monotoneOn (mem_Ici.mpr hc) (mem_Ici.mpr (hc.trans hd)) hd
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh),
    dist_comm c,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd),mul_comm]
  exact H_lipschitz hc hd

lemma continuous_H : ContinuousOn H (Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K:=⟨B,(add_pos mpos len).le⟩) ?_).continuousOn
  intro x hx y hy
  rcases le_total x y with e|e
  · exact dist_bound hx e
  rw [dist_comm,dist_comm x];exact dist_bound hy e

def segment := {c : ℝ | 0≤c ∧ H c=C+c*B}
def threshold := sSup segment

lemma closed_segment : IsClosed segment := by
  have h : Continuous (fun x : ℝ => H (max x 0)) :=
    continuous_H.comp_continuous (by fun_prop) (fun _ => mem_Ici.mpr (le_max_right _ _))
  have he : segment=Ici (0:ℝ) ∩ {x : ℝ | H (max x 0)=C+x*B} := by
    ext x
    simp only [segment,mem_ofPred_eq,mem_inter_iff,mem_Ici]
    exact and_congr_right fun hx => by rw [max_eq_left hx]
  rw [he]
  exact isClosed_Ici.inter (isClosed_eq h (by fun_prop))

lemma initial_mem : initial∈segment := by
  have hi : 0≤ initial := by linarith only [constants.2.2.2.1]
  exact ⟨hi,through_initial hi le_rfl⟩

lemma bounded_segment : BddAbove segment :=
  ⟨47,fun _ hx => (limit_upper hx.1 hx.2).le⟩

lemma end_mem : threshold∈segment :=
  closed_segment.csSup_mem ⟨_,initial_mem⟩ bounded_segment

theorem threshold_bounds : 1408621668266/100000000000< threshold ∧ threshold<47 := by
  have h : initial≤ threshold := le_csSup bounded_segment initial_mem
  exact ⟨by linarith only [constants.2.2.2.1,h],limit_upper end_mem.1 end_mem.2⟩

theorem initial_interval (hc : 0≤c) : H c=C+c*B ↔ c≤ threshold :=
  ⟨fun h => le_csSup bounded_segment ⟨hc,h⟩,left end_mem.2 hc⟩

theorem model :
    StrictMonoOn H (Ici 0) ∧ ConcaveOn ℝ (Ici 0) H ∧ ContinuousOn H (Ici 0) ∧
    (∀ c≥0, C+c*slope ≤ H c ∧ H c ≤ C+c*B ∧ (H c=C+c*B ↔ c≤ threshold)) ∧
    Tendsto (fun c : ℝ => H c/c) atTop (𝓝 slope) :=
  ⟨strict,concave,continuous_H,fun _ hc => ⟨lower hc,H_le hc,initial_interval hc⟩,asymptotic_slope⟩

end PL01.Family.Coin.Noise
