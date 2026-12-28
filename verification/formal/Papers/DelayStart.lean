import Papers.CloseSeries
/-! Straighten the initial part by postponing departure. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
namespace Delay
open PL01.Family.Interp.Billiard.Trace (Along)
omit [Fintype ι]

lemma project (h : Along x y z) : x+‖y-x‖ • direction (z-x)=y := by
  unfold Along at h
  by_cases h0 : z-x=0
  · have e : y-x=0 := norm_eq_zero.mp (by rw [h0,norm_zero] at h;linarith [norm_nonneg (y-x),norm_nonneg (z-y)])
    simp [sub_eq_zero.mp e]
  have hi : ⟪z-x,y-x⟫=‖z-x‖*‖y-x‖ := by
    have e := norm_sub_sq_real (z-x) (y-x)
    rw [sub_sub_sub_cancel_right] at e
    nlinarith [congrArg (fun t : ℝ => t^2) (show ‖z-y‖=‖z-x‖-‖y-x‖ by linarith)]
  have hn := (norm_pos_iff.mpr h0).ne'
  have he : ‖‖y-x‖ • direction (z-x)-(y-x)‖^2=0 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      dir_norm h0,real_inner_smul_left,direction,real_inner_smul_left,hi]
    field_simp;ring
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he)),add_sub_cancel]

def start (x y : E) (t : ℝ) := t-‖y-x‖
def launch (x y : E) (t r : ℝ) := x+max 0 (r-start x y t) • direction (y-x)
def delay (P : Arena E ι) (X : ℝ → E) (t r : ℝ) :=
  if r ≤ t then launch P.x (X t) t r else X r

lemma arrives (x y : E) (t : ℝ) : launch x y t t=y := by
  rw [launch,start,sub_sub_cancel,max_eq_right (norm_nonneg _)]
  exact project (by simp [Along])

lemma launch_dist (x y : E) (t : ℝ) (hab : a ≤ b) :
    ‖launch x y t b-launch x y t a‖ ≤ b-a := by
  have he : ‖direction (y-x)‖ ≤ 1 := by
    by_cases h : y-x=0
    · simp [h,direction]
    exact (dir_norm h).le
  rw [launch,launch,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl (by linarith)))]
  apply (mul_le_of_le_one_right (sub_nonneg.mpr (max_le_max le_rfl (by linarith))) he).trans
  generalize start x y t = c
  rcases le_total b c with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr (hab.trans h))];linarith
  rw [max_eq_right (sub_nonneg.mpr h)]
  linarith [le_max_right 0 (a-c)]

lemma rest (h : t ≤ r) : delay P X t r=X r := by
  rcases h.eq_or_lt with rfl|e
  · simp [delay,arrives]
  simp [delay,e.not_ge]

lemma waits (h : r ≤ start P.x (X t) t) : delay P X t r=P.x := by
  have ht := h.trans (sub_le_self _ (norm_nonneg _))
  rw [delay,ite_eq_left ht,launch,max_eq_left (sub_nonpos.mpr h),zero_smul,add_zero]

lemma launch_lip (h : P.Route X 0) (ht : t ∈ Icc (0:ℝ) P.T)
    (ha : a ∈ Icc (0:ℝ) P.T) (hb : b ∈ Icc (0:ℝ) P.T) (hab : a ≤ b) :
    ‖delay P X t b-delay P X t a‖ ≤ b-a := by
  rcases le_total b t with hbt|htb
  · rw [delay,ite_eq_left hbt,delay,ite_eq_left (hab.trans hbt)]
    exact launch_dist _ _ _ hab
  rw [rest htb]
  rcases le_total t a with hta|hat
  · rw [rest hta]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using h.2.2.1 a ha b hb
  rw [delay,ite_eq_left hat]
  have hg := launch_dist P.x (X t) t hat
  rw [arrives] at hg
  have hl := h.2.2.1 _ ht _ hb
  rw [abs_of_nonneg (sub_nonneg.mpr htb)] at hl
  apply (norm_sub_le_norm_sub_add_norm_sub _ (X t) _).trans
  linarith
end Delay

end PL01.Family.Interp.Billiard
