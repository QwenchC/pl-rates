import Papers.MirrorFort
import Papers.MirrorIntegrate
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

open Forms
lemma envelope (D : B.Radial ∨ B.Straight) (ht : 0< t) (hh : t≤B.z) :
    a1 (gamma ℓ t) (ℓ*t^2) (slope ℓ t*t^2) (t^2) ≤ B.S t ∨
    a2 (gamma ℓ t) (ℓ*t^2) (slope ℓ t*t^2) (slope ℓ t*w t) ≤ B.S t := by
  have hm : t∈B.arcSet := ⟨by linarith only [ht,hh],hh⟩
  have hi := B.run.inside_arc hm
  have hd := sub_pos.mpr B.run.lt
  have ho := origin_pos D
  have hl := average D ht hh
  refine fort hd ht (gp B.run.lt hi) (npos B.run.lt hi) (B.run.nn _ hm).1 ho ?_ ?_ ?_
  · linarith only [origin_ge D,mul_le_mul_of_nonneg_left hh hd.le]
  · rw [Cutoff.gs B.run.lt hi]
    linarith only [hl,mul_nonneg (Rp B.run.lt hi).le (B.run.nn _ (neg_mem hm)).1]
  rw [mul_assoc t (gamma ℓ t),Cutoff.gs B.run.lt hi]
  linarith only [start D ht hh,mul_le_mul_of_nonneg_left hl ht.le]

lemma one_bound (hl : -1≤ℓ) (h1 : ℓ<1) (he : |t|<1) :
    0≤1+ℓ*gamma ℓ t^2*t^2 := by
  have h : gamma ℓ t^2 ≤ 1 := by nlinarith only [Cutoff.gamma_le h1 he,gp h1 he]
  have ht := wpos he
  rw [w] at ht
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg (gamma ℓ t))
    (sq_nonneg t)),mul_le_mul_of_nonneg_right h (sq_nonneg t),ht]

lemma aff_bound (D : B.Radial ∨ B.Straight) (hl : ℓ≤3/4)
    (ht : 0< t) (hh : t≤B.z) :
    0≤aff ℓ (gamma ℓ t) (t^2) (slope ℓ t*t^2) (w t) (B.S t) := by
  have hm : t∈B.arcSet := ⟨by linarith only [ht,hh],hh⟩
  have hi := B.run.inside_arc hm
  have hg := gp B.run.lt hi
  have hd := sub_pos.mpr B.run.lt
  have hw := wpos hi
  obtain ⟨ha,hb⟩ := Forms.cover hg.le (Cutoff.gamma_le B.run.lt hi) B.run.hl hl
  have he := e_id B.run.lt hi
  have hu := u_id B.run.lt hi
  have hv := h_id B.run.lt hi
  have hp := slope_pos B.run.lt hi
  have hi' : 0≤1+ℓ*gamma ℓ t^2*t^2 := one_bound B.run.hl B.run.lt hi
  have hu' := (B.run.s_max hm).trans B.s_unit
  by_cases h : 0≤2*w t-slope ℓ t*t^2*(3-t^2)
  · have hs := (B.run.nn _ hm).1
    have h0 := sub_nonneg.mpr hu'
    unfold aff
    positivity
  have hcoef := sub_nonneg.mpr ((lt_of_not_ge h).le.trans
    (mul_nonneg hw.le hi'))
  rcases envelope D ht hh with h₁|h₂
  · have h1 := first_form he hu hv hp hg (sq_nonneg _) ha
    unfold aff at *
    linarith only [h1,mul_le_mul_of_nonneg_left h₁ hcoef]
  have h2 := second_form he hu hv hp hg hb
  unfold aff at *
  linarith only [h2,mul_le_mul_of_nonneg_left h₂ hcoef]

end PL01.Family.PG.Transfer.Seed.Mirror
