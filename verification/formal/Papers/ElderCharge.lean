import Papers.ElderEnergy
import Papers.PerturbationUnique
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Dual
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open MeasureTheory Metric Interp
open scoped RealInnerProductSpace Interval
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R a t x y : ℝ} {X : ℝ → E} {d : Data E} {P T : Law a}

/-- The actual wall and squared-derivative terms displayed in III §4. -/
def fullCharge (P : Law a) (g : Data E) (i : Fin 3) (X : ℝ → E) :=
  P.walls g (g i).rest X + ∫ t,squareError P g X t ∂timeMeasure

omit [CompleteSpace E] in
lemma speed_deficit {i : Fin 3} (H : Travel a (d i) X) (ha : 0<a)
    (ht : t∈Ioo (0:ℝ) 1) : 0≤(d i).rest-a*‖deriv X t‖^2/2 := by
  rw [sub_nonneg,← Site.height ha H.nn]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (H.speed.deriv_le ht) _) ha.le) two_pos.le

lemma full_le {i : Fin 3} (H : Travel a (d i) X) (ha : 0<a) (hp : SummableRatios P) :
    fullCharge P d i X ≤ charge P d i X := by
  apply add_le_add le_rfl
  apply integral_mono_ae (square_integrable H.speed hp ha d) (P.rest_int d H.speed _)
  filter_upwards [split_energy H.speed hp ha d (d i).rest,Speed.inner_ae,P.omega_pos]
    with t he ht hw
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg hw.1 (speed_deficit H ha ht))

lemma constant_full {i : Fin 3} (ha : 0<a) (hp : SummableRatios P) (hr : (d i).rest=0) :
    fullCharge P d i (fun _ => (d i).y)=constantCharge P d i := by
  rw [← constant_cost P hr,fullCharge,charge]
  congr 1
  have hs : Speed 0 (fun _ : ℝ => (d i).y) := ⟨le_rfl,by intros;simp⟩
  apply integral_congr_ae
  filter_upwards [split_energy hs hp ha d (d i).rest] with t ht
  simpa only [hr,deriv_const',norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_div,
    sub_zero,add_zero] using ht.symm

variable {Q r b δ Δ η : ℝ} {Y : ℝ → E}

theorem Certificate.with_square (C : Certificate P T Q r b δ)
    (ha : 0<a) (hp : SummableRatios P) (ht : SummableRatios T)
    (h : Probes d r b δ Δ (η+Δ*P.U 2)) (hx : Travel a (d 0) X) (hy : Travel a (d 1) Y) :
    (d 2).val-Q*(d 0).val+changeTerm P T d Δ η ≤
      -fullCharge P d 0 X-fullCharge T d 1 Y := by
  rw [C.master h hx hy]
  exact sub_le_sub (neg_le_neg (full_le hx ha hp)) (full_le hy ha ht)

end PL01.Family.TwoQuery.Dual
