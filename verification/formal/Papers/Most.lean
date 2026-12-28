import Papers.Arena
/-! Equality and envelope calculus for the conjugate of truncated length. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}

def gain (x z : E) := ⟪x,z⟫-‖z‖
def profit (x : E) := max (‖x‖-1) 0
def direction (x : E) := ‖x‖⁻¹ • x
def Wins (x z : E) := ‖z‖ ≤ 1 ∧ gain x z=profit x

lemma gain_le (x : E) (hz : ‖z‖ ≤ 1) : gain x z ≤ profit x := by
  unfold gain profit
  have h := real_inner_le_norm x z
  rcases le_total ‖x‖ 1 with hu|hu
  · exact le_max_of_le_right (by nlinarith [norm_nonneg z])
  exact le_max_of_le_left (by nlinarith)

omit [InnerProductSpace ℝ E] in
lemma profit_lip (x y : E) : |profit x-profit y| ≤ ‖x-y‖ := by
  unfold profit
  have h := norm_sub_norm_le x y
  have h' := norm_sub_norm_le y x
  rw [norm_sub_rev] at h'
  have := norm_nonneg (x-y)
  simp only [max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

lemma dir_norm (hx : x ≠ 0) : ‖direction x‖=1 := by
  simp [direction,norm_smul,hx]
lemma win_dir (hx : 1 < ‖x‖) : Wins x (direction x) := by
  have h0 := zero_lt_one.trans hx
  have h1 := dir_norm (norm_pos_iff.mp h0)
  refine ⟨h1.le,?_⟩
  rw [gain,profit,max_eq_left (sub_nonneg.mpr hx.le),h1,direction,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
lemma played (x : E) : ∃ z, Wins x z := by
  rcases lt_or_ge 1 ‖x‖ with h|h
  · exact ⟨_,win_dir h⟩
  exact ⟨0,by simp,by simp [gain,profit,sub_nonpos.mpr h]⟩

lemma wins_iff : Wins x z ↔ ‖z‖ ≤ 1 ∧ ∀ w, ‖w‖ ≤ 1 → gain x w ≤ gain x z := by
  refine ⟨fun h => ⟨h.1,fun w hw => (gain_le x hw).trans_eq h.2.symm⟩,?_⟩
  obtain ⟨w,hw⟩ := played x
  exact fun h => ⟨h.1,le_antisymm (gain_le x h.1) (hw.2.ge.trans (h.2 _ hw.1))⟩

lemma Wins.unit (h : Wins x z) (hp : 0 < profit x) : ‖z‖=1 ∧ x=‖x‖ • z := by
  have hx : 1 < ‖x‖ := by unfold profit at hp;grind
  have he := h.2
  rw [gain,profit,max_eq_left (sub_nonneg.mpr hx.le)] at he
  have hz := h.1
  have h1 : ‖z‖=1 := by nlinarith [real_inner_le_norm x z]
  refine ⟨h1,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  have hh : ‖x-‖x‖ • z‖^2=0 := by
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,Real.norm_eq_abs,abs_norm,h1]
    rw [h1] at he
    linear_combination -2*‖x‖*he
  exact sq_eq_zero_iff.mp hh

lemma Wins.dir (h : Wins x z) (hp : 0 < profit x) : z=direction x := by
  have hn : 1 < ‖x‖ := by unfold profit at hp;grind
  unfold direction
  conv_rhs => arg 2;rw [(h.unit hp).2]
  rw [inv_smul_smul₀ (zero_lt_one.trans hn).ne']

lemma Wins.diff (h : Wins (U s) z) (hu : HasDerivAt U y s)
    (hp : HasDerivAt (fun t => profit (U t)) q s) :
    q=⟪y,z⟫ := by
  have hd := hp.sub ((hu.inner ℝ (hasDerivAt_const s z)).sub_const ‖z‖)
  have hm : IsLocalMin (fun t => profit (U t)-gain (U t) z) s := by
    apply Eventually.of_forall
    intro t;dsimp only;rw [h.2,sub_self];exact sub_nonneg.mpr (gain_le _ h.1)
  have he := hm.hasDerivAt_eq_zero hd
  simpa [sub_eq_zero] using he

end PL01.Family.Interp.Billiard
