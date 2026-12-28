import Papers.JuncoEntries
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}

def beta (L : Frame p ℓ) (rad : Bool) (z : ℝ) := if rad then L.rβ z else L.sβ z
def level (L : Frame p ℓ) (rad : Bool) (z : ℝ) := if rad then L.rL z else L.sL z
def marker (L : Frame p ℓ) (rad : Bool) (z : ℝ) := if rad then Frame.yR p ℓ z else L.yS z

def Best (p ℓ b R : ℝ) : Prop :=
  0<b ∧ (∀ n : ℕ, IsGreatest (Outer.ratios p ℓ b n) (R^n)) ∧
    ∀ y>0,y≠b → ∀ n : ℕ,0< n → R^n< sSup (Outer.ratios p ℓ y n)

variable (J : L.Join t) {rad : Bool}
include J

lemma in_branch (hz : 0<z) (hu : z<1) (hd : 0<L.delta z) : z∈Ioo (0:ℝ) t := by
  rw [Frame.delta_eq] at hd
  have h : L.ratio z<1 :=
    sub_pos.mp (pos_of_mul_pos_right hd (by positivity))
  exact ⟨hz,(L.ratio_strict.lt_iff_lt ⟨hz.le,hu⟩ ⟨J.hz.le,J.hu⟩).mp (h.trans_eq J.one.symm)⟩

lemma valid_beta (rad : Bool) (hz : z∈Ioo (0:ℝ) t) :
    beta L rad z∈Ioo (L.rβ 0) (cut ℓ) := by
  have h := Ioo_subset_Icc_self hz
  cases rad
  · refine ⟨J.before.trans_le (J.s_range h).1,?_⟩
    rw [← L.line_zero]
    exact J.line_decreasing (left_mem_Icc.mpr J.hz.le) h hz.1
  exact ⟨J.radial_increasing (left_mem_Icc.mpr J.hz.le) h hz.1,
    (J.r_range h).2.trans_lt J.after⟩

lemma evaluated (rad : Bool) (hz : z∈Ioo (0:ℝ) t) :
    L.amp t (beta L rad z)=1/level L rad z ∧
    L.mark t (beta L rad z)=squash (marker L rad z) := by
  have h := Ioo_subset_Icc_self hz
  rw [Frame.amp,J.center (Ioo_subset_Icc_self (valid_beta J rad hz)),Frame.L0]
  cases rad
  · exact ⟨congrArg (1/·) (J.r_eval J.L_eq h),J.ms (Ioo_subset_Ioc_self hz)⟩
  exact ⟨congrArg (1/·) (J.l_eval h),J.mr h⟩

lemma optimal {b : ℝ} (hb : b∈Ioo (L.rβ 0) (cut ℓ)) (he : L.mark t b=1/2) :
    Best p ℓ b (L.amp t b^2) := by
  have hp := lt_trans (by norm_num : (0:ℝ)<1/2) (L.radial_zero.1.trans hb.1)
  refine ⟨hp,fun n => ?_,fun y hy hn n h => ?_⟩
  · rw [← pow_mul];exact J.sharp_all hp n
  rw [(J.sharp_all hy n).csSup_eq,← pow_mul]
  exact J.best hb he hy hn h

lemma root_best (hz : z∈Ioo (0:ℝ) t) (hm : marker L rad z=1) :
    Best p ℓ (beta L rad z) ((1/level L rad z)^2) := by
  obtain ⟨he,hf⟩ := evaluated J rad hz
  rw [← he]
  apply optimal J (valid_beta J rad hz)
  rw [hf,hm,squash];norm_num

end PL01.Family.PG.Transfer.Columns
