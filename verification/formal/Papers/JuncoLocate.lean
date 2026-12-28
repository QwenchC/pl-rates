import Papers.JuncoChoice
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}

def OptimumDigits (p ℓ a b c d : ℝ) :=
  ∃ β R, Best p ℓ β R ∧ 1/β∈Ioo a b ∧ R∈Ioo c d

def StepDigits (p ℓ β c d : ℝ) :=
  ∃ R∈Ioo c d, ∀ N : ℕ, IsGreatest (Outer.ratios p ℓ β N) (R^N)

variable {rad : Bool} {a b c d l r : ℝ}

lemma mark_ct (H : L.Spot z) (hz : 0<z) (rad : Bool) :
    ContinuousAt (marker L rad) z := by
  have hc := H.o_cont
  have h := sub_pos.mpr L.gap
  cases rad
  · change ContinuousAt L.yS z
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  change ContinuousAt (Frame.yR p ℓ) z
  unfold Frame.yR;fun_prop

lemma step_ct (H : L.Spot z) (rad : Bool) :
    ContinuousAt (beta L rad) z := by
  cases rad
  · exact H.bs_cont
  exact H.br_cont

lemma between {f : ℝ → ℝ} {u : ℝ} (hle : l≤r) (h : ContinuousOn f (Icc l r))
    (hc : u∈uIcc (f l) (f r)) : ∃ z∈Icc l r,f z=u := by
  rw [← uIcc_of_le hle] at h ⊢
  exact intermediate_value_uIcc h hc

lemma use_opt (L : Frame p ℓ) (rad : Bool) (hl : 0<l) (hr : r<1) (hle : l≤r)
    (hj : 0<L.delta r) (hm : 1∈uIcc (marker L rad l) (marker L rad r))
    (hb : ∀ z∈Icc l r,1/beta L rad z∈Ioo a b ∧ (1/level L rad z)^2∈Ioo c d) :
    OptimumDigits p ℓ a b c d := by
  obtain ⟨t,J,_⟩ := L.junction
  have ht := in_branch J (hl.trans_le hle) hr hj
  have hi : Icc l r⊆Ioo (0:ℝ) t := Icc_subset_Ioo hl ht.2
  obtain ⟨z,hz,h⟩ := between hle (fun z hs =>
    (mark_ct (J.spot (Ioo_subset_Icc_self (hi hs))) (hi hs).1 rad).continuousWithinAt) hm
  exact ⟨_,_,root_best J (hi hz) h,hb z hz⟩

lemma use_step (L : Frame p ℓ) (rad : Bool) (hl : 0<l) (hr : r<1) (hle : l≤r)
    (hj : 0<L.delta r) (hm : x∈uIcc (beta L rad l) (beta L rad r))
    (hb : ∀ z∈Icc l r,(1/level L rad z)^2∈Ioo c d) :
    StepDigits p ℓ x c d := by
  obtain ⟨t,J,_⟩ := L.junction
  have ht := in_branch J (hl.trans_le hle) hr hj
  have hi : Icc l r⊆Ioo (0:ℝ) t := Icc_subset_Ioo hl ht.2
  obtain ⟨z,hz,rfl⟩ := between hle (fun z hs =>
    (step_ct (J.spot (Ioo_subset_Icc_self (hi hs))) rad).continuousWithinAt) hm
  have hp := lt_trans (by norm_num : (0:ℝ)<1/2)
    (L.radial_zero.1.trans (valid_beta J rad (hi hz)).1)
  refine ⟨_,hb z hz,fun n => ?_⟩
  rw [← (evaluated J rad (hi hz)).1,← pow_mul]
  exact J.sharp_all hp n

lemma rises (h : x<z) (g : z<y) : z∈uIcc x y := by
  rw [uIcc_of_le (h.trans g).le]; exact ⟨h.le,g.le⟩
lemma falls (h : z<x) (g : y<z) : z∈uIcc x y := by
  rw [uIcc_comm];exact rises g h

end PL01.Family.PG.Transfer.Columns
