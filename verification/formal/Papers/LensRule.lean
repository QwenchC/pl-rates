import Papers.LensChord
/-! A single scalar switch rule covers all times and contact regimes. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}
open InnerProductGeometry
variable {w g : E}

def switch (a l d W : ℝ) := √((d-W^2)/(l*(a-l)))
def Check (a l d T : ℝ) (w g : E) : Prop :=
  ‖w‖^2 ≤ d ∧ (switch a l d ‖w‖ < T →
    InnerProductGeometry.angle g w ≤ turn a l d T (switch a l d ‖w‖) ‖w‖ ‖g‖)

theorem rule (hl : 0 < l) (ha : l < a) (hT : 0 ≤ T)
    (hg : ‖g‖^2=d+l*a*T^2) (hG : a^2*T^2 ≤ ‖g‖^2) (hv : ‖g-w‖ ≤ l*T) :
    Fits a l d T w g ↔ Check a l d T w g := by
  let s := switch a l d ‖w‖
  have hs : 0 ≤ s := sqrt_nonneg _
  have hq := mul_pos hl (sub_pos.mpr ha)
  have eq (h : ‖w‖^2 ≤ d) : ‖w‖^2=d-l*(a-l)*s^2 := by
    have h' : s^2=(d-‖w‖^2)/(l*(a-l)) := sq_sqrt (div_nonneg (sub_nonneg.mpr h) hq.le)
    rw [h',mul_div_cancel₀ _ hq.ne'];ring
  have lens (ht : 0 < T) : Lens a l d T := ⟨hl,ha,ht,by linarith⟩
  have en (h : ‖w‖^2 ≤ d) (ht : s < T) : Ends a l d T s w g :=
    ⟨lens (hs.trans_lt ht),⟨hs,ht⟩,hg,eq h,hv⟩
  constructor
  · rintro ⟨X,h⟩
    have hw := h.inside 0 (left_mem_Icc.mpr hT)
    rw [h.left] at hw
    have hn : ‖w‖^2 ≤ d := by linarith
    exact ⟨hn,fun ht => (en hn ht).need ⟨X,h⟩⟩
  rintro ⟨hw,h⟩
  rcases lt_or_ge s T with ht|ht
  · exact (en hw ht).enough (h ht)
  rcases hT.eq_or_lt with rfl|ht'
  · have e : g=w := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hv)
      (norm_nonneg _)))
    subst g
    refine ⟨fun _ => w,rfl,rfl,fun t _ u _ => ?_,fun t _ => ?_⟩
    · simp;positivity
    exact hw.trans (le_add_of_nonneg_right (mul_nonneg (mul_pos hl (hl.trans ha)).le (sq_nonneg _)))
  apply (lens ht').chord hg _ hv
  rw [eq hw]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT ht 2) hq.le) _

end Interp.Anchor
end PL01.Family
