import Papers.ReadWall
/-! The principal support follows from uniform horizontal progress. -/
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

lemma rise_bound (ht : t ∈ Icc (0:ℝ) (clock h n)) :
    L.u/4*(clock h n-t) ≤ ⟪B.e,L.actual B R h (clock h n)-L.actual B R h t⟫ := by
  rcases le_total L.d t with e|e
  · apply le_trans _ (H.forward e ht.2 le_rfl).2
    linarith only [mul_le_mul_of_nonneg_right L.ushort.le (sub_nonneg.mpr ht.2),
      sub_nonneg.mpr ht.2]
  have h1 : ⟪B.e,L.actual B R h t⟫ ≤ 0 := by
    rw [Ready.initial (L:=L) (B:=B) (R:=R) (h:=h) e,front,pivot,real_inner_smul_right,B.first]
    have hh := H.hh;have he := R.he
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht.1 L.dpos.le)
      (by linarith [L.hc,show 0≤h^3*ε by positivity])
  have h2 := (H.forward L.dsmall.le H.horizon.1 le_rfl).2
  rw [inner_sub_right,Ready.spot (L:=L) (B:=B) (R:=R) (h:=h) L.dsmall.le le_rfl,middle,B.first] at h2
  rw [inner_sub_right]
  linarith only [h1,h2,H.narrow,H.horizon.1,
    mul_le_mul_of_nonneg_left (show clock h n-t ≤ 2 by linarith [H.horizon.2,ht.1]) L.hu.le]

lemma recorded_prime (hk : 0<K) (he : 2*a+max (-m) 0=K*(L.u/4)) :
    CurveHull.Recorded a m (clock h n) (L.actual B R h) (L.prime B n ε K h) := by
  rw [prime]
  constructor
  · refine ⟨clock h n,right_mem_Icc.mpr H.trail.ht.le,?_⟩
    rw [site_y,site_height,H.goal_eq];simp
  intro t ht
  rw [Site.test,site_y,site_height,← H.goal_eq]
  set Z := L.actual B R h (clock h n)-L.actual B R h t
  change a*(clock h n)^2/2+⟪K • B.e,L.actual B R h t-L.actual B R h (clock h n)⟫-
    m/2*‖L.actual B R h t-L.actual B R h (clock h n)‖^2 ≤ _
  rw [← neg_sub (L.actual B R h (clock h n)),real_inner_smul_left,inner_neg_right,norm_neg]
  have hl : ‖Z‖ ≤ clock h n-t := H.trail.moves t _ ht.1 ht.2 le_rfl
  have hd : ‖Z‖^2 ≤ 2*(clock h n-t) :=
    (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by nlinarith [H.horizon.2,ht.1,ht.2])
  have hg := mul_le_mul_of_nonneg_right (le_max_left (-m) 0) (sq_nonneg ‖Z‖)
  have hq := mul_le_mul_of_nonneg_left hd (le_max_right (-m) 0)
  have hs : clock h n^2-t^2 ≤ 4*(clock h n-t) := by
    linarith only [mul_le_mul_of_nonneg_right
      (show clock h n+t ≤ 4 by linarith [ht.2,H.horizon.2]) (sub_nonneg.mpr ht.2)]
  have hi := mul_le_mul_of_nonneg_left (H.rise_bound ht) hk.le
  rw [← mul_assoc,← he] at hi
  change a*(clock h n)^2/2+K*(-⟪B.e,Z⟫)-m/2*‖Z‖^2 ≤ _
  change _ ≤ K*⟪B.e,Z⟫ at hi
  linarith only [hg,hq,hi,mul_le_mul_of_nonneg_left hs L.ha.le]

end Ready

end Layout

end PL01.Family.Interp.PlaneTest
