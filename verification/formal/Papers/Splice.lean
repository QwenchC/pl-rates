import Papers.Arena
/-! Replace a time interval by any segment, translating the later path. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}

def spent (s t u : ℝ) := u-min s u-(max t u-t)
def patch (X : ℝ → E) (s t : ℝ) (v : E) (u : ℝ) :=
  X (min s u)+spent s t u • v+(X (max t u)-X t)
def bill (L : ℝ → ℝ) (s t k u : ℝ) :=
  L (min s u)+spent s t u*k+(L (max t u)-L t)

lemma spent_up (h : s ≤ t) : Monotone (spent s t) := by
  intro x y hxy;unfold spent
  simp only [min_def,max_def]
  split_ifs <;> linarith

lemma Pilot.splice (H : Pilot T x X L) (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hst : s ≤ t) (hv : ‖z‖ ≤ 1) :
    Pilot T x (patch X s t z) (bill L s t ‖z‖) := by
  refine ⟨by simp [patch,spent,min_eq_right hs.1,max_eq_left ht.1,H.start],
    by simp [bill,spent,min_eq_right hs.1,max_eq_left ht.1,H.init],?_⟩
  intro u hu v hv' huv
  have h1 (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : min s r ∈ Icc (0:ℝ) T :=
    ⟨le_min hs.1 hr.1,(min_le_left _ _).trans hs.2⟩
  have h2 (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : max t r ∈ Icc (0:ℝ) T :=
    ⟨ht.1.trans (le_max_left _ _),max_le ht.2 hr.2⟩
  obtain ⟨h3,h4⟩ := H.steps _ (h1 u hu) _ (h1 v hv') (min_le_min le_rfl huv)
  obtain ⟨h5,h6⟩ := H.steps _ (h2 u hu) _ (h2 v hv') (max_le_max le_rfl huv)
  have h7 := sub_nonneg.mpr (spent_up hst huv)
  unfold patch bill
  constructor
  · rw [add_sub_add_comm,sub_sub_sub_cancel_right,add_sub_add_comm,← sub_smul]
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h7]
    linarith
  have h8 := mul_le_mul_of_nonneg_left hv h7
  unfold spent at h8 ⊢;linarith

lemma patch_early (X : ℝ → E) (h : s ≤ t) (z : E) (hr : r ≤ s) :
    patch X s t z r=X r := by
  simp [patch,spent,min_eq_right hr,max_eq_left (hr.trans h)]

lemma patch_late (X : ℝ → E) (h : s ≤ t) (z : E) (hr : t ≤ r) :
    patch X s t z r-X r=(t-s) • z-(X t-X s) := by
  unfold patch spent
  rw [min_eq_left (h.trans hr),max_eq_right hr,show r-s-(r-t)=t-s by ring]
  abel

lemma bill_late (L : ℝ → ℝ) (h : s ≤ t) (k : ℝ) (hr : t ≤ r) :
    bill L s t k r-L r=(t-s)*k-(L t-L s) := by
  unfold bill spent
  rw [min_eq_left (h.trans hr),max_eq_right hr]
  ring

end PL01.Family.Interp.Billiard
