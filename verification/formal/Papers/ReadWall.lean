import Papers.PathTube
/-! The full family of retained walls holds at every physical time. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E)
variable (R : Repair L.b ε n j)

namespace Ready
variable {L : Layout a m} {B : Axes E} {R : Repair L.b ε n j} (H : L.Ready B R h)
include H

lemma front_wall (hi : i<n) (ht : t ∈ Icc (0:ℝ) L.d) :
    (L.wall B i h).test m (L.actual B R h t) ≤ a*t^2/2 := by
  let Z := L.actual B R h t
  have he : ⟪L.G B i h,Z⟫ ≤ 0 := by
    unfold Z
    rw [Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) ht.2,front,real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht.1 L.dpos.le) (H.start i hi)
  have hn : ‖Z‖ ≤ t :=
    H.trail.size ⟨ht.1,ht.2.trans (L.dsmall.le.trans H.horizon.1)⟩
  rw [wall,Site.test,site_y,site_height,sub_zero,zero_add]
  change ⟪L.G B i h,Z⟫-m/2*‖Z‖^2 ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) L.ha.le,
    mul_nonneg L.pos.le (sq_nonneg ‖Z‖)]

lemma middle_wall (i : ℕ) (ht : t ∈ Icc L.d 1) :
    (L.wall B i h).test m (L.actual B R h t) ≤ a*t^2/2 := by
  have hp := H.hh
  have hi : 0 ≤ a*clock h i-m*(t-clock h i)+m/2*(h^3*ε) := by
    unfold clock
    have h1 := mul_nonneg L.pos.le (show 0 ≤ h*i by positivity)
    linarith only [h1,mul_nonneg H.low (L.dpos.le.trans ht.1),
      mul_nonneg H.high (sub_nonneg.mpr ht.2)]
  apply sub_nonneg.mp
  rw [Ready.spot (L:=L) (B:=B) (R:=R) (h:=h) ht.1 ht.2,middle,L.slack]
  have he := R.he
  linarith only [mul_nonneg hi (show 0 ≤ h^3*ε by positivity),
    mul_nonneg (div_nonneg L.pos.le two_pos.le) (sq_nonneg (t-clock h i)),
    mul_nonneg (mul_nonneg L.ha.le (pow_pos hp 3).le) (Ladder.nonnegative L.b i)]

lemma recorded_wall (hi : i<n) (he : i≠j) :
    CurveHull.Recorded a m (clock h n) (L.actual B R h) (L.wall B i h) := by
  constructor
  · refine ⟨0,left_mem_Icc.mpr H.trail.ht.le,?_⟩
    rw [wall,site_y,site_height,Ready.origin (L:=L) (B:=B) (R:=R) (h:=h)];simp
  intro t ht
  rcases le_total t L.d with e|e
  · exact H.front_wall hi ⟨ht.1,e⟩
  rcases le_total t 1 with f|f
  · exact H.middle_wall i ⟨e,f⟩
  rw [Ready.moving (L:=L) (B:=B) (R:=R) (h:=h) f]
  have h1 := H.walls i hi he _ (H.quotient f ht.2)
  rwa [H.back] at h1

end Ready

end Layout

end PL01.Family.Interp.PlaneTest
