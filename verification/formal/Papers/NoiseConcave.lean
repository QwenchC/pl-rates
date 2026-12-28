import Papers.NoiseBound
import Papers.NoiseCone
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma H_bound (hc : 0≤c) (h : ∀ A, Valid c A → score c A≤x) : H c≤x := by
  apply csSup_le (live hc)
  rintro _ ⟨A,F,rfl⟩
  exact h A F

lemma scale_H (hc : 0≤c) (hs : 0≤ s) (h : ∀ A, Valid c A → s*score c A≤x) :
    s*H c≤x := by
  rcases hs.eq_or_lt with e|e
  · simpa [← e] using h _ (idle_ok hc)
  rw [mul_comm,← le_div_iff₀ e]
  exact H_bound hc (fun _ F => (le_div_iff₀ e).mpr (by rw [mul_comm];exact h _ F))

theorem concave : ConcaveOn ℝ (Ici 0) H := by
  refine ⟨convex_Ici _,?_⟩
  intro c hc d hd s t hs ht he
  change 0≤c at hc
  change 0≤d at hd
  change s*H c+t*H d≤H (s*c+t*d)
  rw [← le_sub_iff_add_le]
  apply scale_H hc hs
  intro A F
  rw [le_sub_iff_add_le,← le_sub_iff_add_le']
  apply scale_H hd ht
  intro D G
  have hp := add_nonneg (mul_nonneg hs hc) (mul_nonneg ht hd)
  have hv := (mix_four hs ht he A.root D.root).trans
    (add_le_add (mul_le_mul_of_nonneg_left F.bound hs) (mul_le_mul_of_nonneg_left G.bound ht))
  have hw := score_le (conic F G hc hd hs ht
    (add_nonneg (mul_nonneg hs F.root) (mul_nonneg ht G.root)) hv) hp
  rw [score_mix] at hw
  linarith only [hw]

lemma increase (hc : 0≤c) (hd : 0≤d) : H c+2*m*d≤H (c+d) := by
  rw [← le_sub_iff_add_le]
  apply H_bound hc
  intro A F
  have hv : A.root^4≤1*A.T+1*(idle d).T := by simpa [idle] using F.bound
  have he := conic F (idle_ok hd) hc hd zero_le_one zero_le_one F.root hv
  have h := score_le he (by positivity)
  rw [score_mix,one_mul,one_mul] at h
  have e : score d (idle d)=2*m*d := by simp [score,idle,gain];ring
  simp only [e,one_mul,show (idle d).root=0 from rfl] at h
  linarith only [h]

theorem strict : StrictMonoOn H (Ici 0) := by
  intro c hc d _ e
  have h := increase hc (sub_nonneg.mpr e.le)
  rw [add_sub_cancel] at h
  exact (lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) mpos) (sub_pos.mpr e))).trans_le h

end PL01.Family.Coin.Noise
