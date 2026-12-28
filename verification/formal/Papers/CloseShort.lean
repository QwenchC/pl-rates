import Papers.CloseCritical
/-! Algebraic tests for the short branch, including the removable zero-angle case. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

namespace Known
variable (H : Known L R κ)
include H

open Sector

lemma sine (h : Scalar L R f) (hs : ∀ x, f x∈Icc 0 (root κ 0)) :
    Scalar L R (fun x => sin (angle κ 0 (f x))) := by
  have ha (x : α) : Quarter (angle κ 0 (f x)) := by
    rcases (hs x).1.eq_or_lt with e|e
    · rw [← e,angle_start,arctan_zero];exact ⟨le_rfl,by positivity⟩
    exact Ioo_subset_Icc_self (alpha_range κ e (hs x).2)
  have hb (x : α) : Quarter (arctan (f x/κ.K)) :=
    ⟨arctan_nonneg.mpr (div_nonneg (hs x).1 κ.Kpos.le),(arctan_lt_pi_div_two _).le⟩
  have ht (x : α) : angle κ 0 (f x)=κ.K*arctan (f x/κ.K) := by simp [angle]
  let A (x : α) (y : ℝ) := Fold κ.K (sin (arctan (f x/κ.K))) y
  apply Scalar.implicit (A:=A)
  · have hh := (h.div H.K).fst
    apply fold_good H.ratio_K _ (Scalar.snd _ _)
    simp only [sin_arctan]
    exact hh.div (Scalar.one.add (hh.pow 2)).sqrt
  · intro x
    exact (arc_eq (hb x) (ha x)).mpr (ht x).symm
  rintro x y ⟨t,h1,h2,hsin,rfl⟩
  rw [ht x,sin_inj (hb x) h1 hsin]

lemma low_k (h : Scalar L R f) (hs : ∀ x, f x∈Icc 0 (root κ 0)) :
    Scalar L R (fun x => lowK κ (f x)) := by
  have hv := ((H.rat .zero h).mul h).div (H.sine h hs)
  refine (Scalar.branch (h.eq .zero) .one hv).congr fun z => ?_
  split
  · next e => rw [e,lowK_at_zero]
  next e => exact (lowK_eq _ (lt_of_le_of_ne (hs z).1 (Ne.symm e))).symm

lemma low_price (h : Scalar L R f) (hs : ∀ x, f x∈Icc 0 (root κ 0)) :
    Scalar L R (fun x => lowD κ (f x)) := by
  simp only [lowD,ite_eq_right H.curved]
  exact ((H.low_k h hs).sub .one).div H.m

lemma low_value (h : Scalar L R f) (hs : ∀ x, f x∈Icc 0 (root κ 0)) :
    Scalar L R (fun x => lowR κ (f x)) := by
  have hc : Scalar L R (fun x => cos (angle κ 0 (f x))) := by
    refine (Scalar.one.sub ((H.sine h hs).pow 2)).sqrt.congr fun z => ?_
    have he : 0≤cos (angle κ 0 (f z)) := by
      rcases (hs z).1.eq_or_lt with e|e
      · simp [← e]
      exact (low_cos κ e (hs z).2).le
    exact (sq_eq_sq₀ (sqrt_nonneg _) he).mp (by
      rw [sq_sqrt',show 1-sin (angle κ 0 (f z))^2=cos (angle κ 0 (f z))^2 by
        linarith [sin_sq_add_cos_sq (angle κ 0 (f z))],max_eq_left (sq_nonneg _)])
  have hr := H.rat .zero h
  have hp := (hr.sub ((H.low_k h hs).mul hc)).div H.m
  simp only [lowR,lowP,ite_eq_right H.curved]
  exact (hr.add (H.a.mul hp)).div (Scalar.one.add H.a)

end Known

end Rates

end PL01.Family.RealSigns
