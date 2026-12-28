import Papers.WeaveRows
import Papers.WeaveMotion
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma major_bound (ht : t∈B.arcSet) :
    2*(1-B.z^2)*R ℓ t≤gamma ℓ B.z*major (B.z^2) ℓ (t/B.z) := by
  have hz := B.run.right
  have h := B.run.inside_arc ht
  have hm : major (B.z^2) ℓ (t/B.z) = n ℓ B.z*w t+w B.z*n ℓ t := by
    unfold major n w
    linear_combination -(1+ℓ-2*ℓ*B.z^2)*rewrite_t B t
  have he : 2*R ℓ B.z*R ℓ t ≤ n ℓ B.z*w t+w B.z*n ℓ t := by
    rw [R,R,n,n,w,w,← ws h,← ws hz,← vs B.run.lt h,← vs B.run.lt hz]
    linarith only [sq_nonneg (W B.z*V ℓ t-V ℓ B.z*W t)]
  change 2*w B.z*R ℓ t≤_
  rw [← Orbit.gamma_R B.run.lt hz,hm]
  linarith only [mul_le_mul_of_nonneg_left he (gp B.run.lt hz).le]

lemma major_pos (ht : t∈B.arcSet) : 0< major (B.z^2) ℓ (t/B.z) :=
  pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num)
    (sub_pos.mpr (zp B))) (Rp B.run.lt (B.run.inside_arc ht))) (major_bound ht))
    (gp B.run.lt B.run.right).le

def pack (t a u : ℝ) := u/(w t*a^2)
lemma pay (ht : t∈B.arcSet) (ha : 0<a) (hu : 0≤u)
    (h : major (B.z^2) ℓ (t/B.z)*(1-B.z^2*(t/B.z)^2)*a^2*i≤2*(1-B.z^2)*u) :
    R ℓ t*i≤gamma ℓ B.z*pack t a u := by
  have hw := wpos (B.run.inside_arc ht)
  have hr := Rp B.run.lt (B.run.inside_arc ht)
  have hg := gp B.run.lt B.run.right
  have hw' := sub_pos.mpr (zp B)
  have hn : 0≤pack t a u := by unfold pack;positivity
  rcases le_total i 0 with hi|hi
  · exact (mul_nonpos_of_nonneg_of_nonpos hr.le hi).trans (mul_nonneg hg.le hn)
  rw [rewrite_t] at h
  change major (B.z^2) ℓ (t/B.z)*w t*a^2*i≤_ at h
  rw [pack,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) hw')
  linear_combination (w t*a^2*i)*major_bound ht+gamma ℓ B.z*h

lemma base_lb (H : Scope B c) (ht : t∈B.arcSet) (ha : 0<a)
    (D : Row (B.z^2) ℓ (t/B.z) a f) :
    R ℓ t*reduced (t/B.z) a (ratio B)≤gamma ℓ B.z*pack t a (f (ratio B)) := by
  refine pay ht ha (D.nn (zp B) H.rq (ru B)) (D.reduced_lb (sq_nonneg _) (zp B)
    (yp ht) ha ?_ H.rq (ru B))
  rw [rewrite_t]
  exact mul_nonneg (major_pos ht).le (wpos (B.run.inside_arc ht)).le

lemma special_lb (ht : t∈B.arcSet) (ha : 0<a)
    (D : Row (B.z^2) ℓ (t/B.z) a f) (hb : B.Radial) :
    R ℓ t*boosted (B.z^2) (t/B.z) a≤gamma ℓ B.z*pack t a (f (ratio B)) := by
  rw [rz hb]
  exact pay ht ha D.b0 (D.boosted_lb (sq_nonneg _) (zp B) (yp ht) ha)

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
