import Papers.SectorFormula
import Papers.ScalarRegion
/-! A total sine and cosine of rational multiples of arcsine, with the real convention outside [-1,1]. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Sector
variable {K t d s w h : ℝ} {m n : ℕ}

lemma fold_saturated (hk : RationalScale K) (hu : K≤1) (hx : 0≤x) (hx' : x≤1) :
    Fold K x y ↔ sin (K*arcsin x)=y := by
  constructor
  · rintro ⟨t,ht,_,rfl,rfl⟩
    rw [arcsin_sin (by linarith [ht.1,pi_pos]) ht.2]
  intro e
  have h := arcsin_nonneg.mpr hx
  exact ⟨arcsin x,⟨h,arcsin_le_pi_div_two _⟩,
    ⟨mul_nonneg hk.1.le h,(mul_le_of_le_one_left h hu).trans (arcsin_le_pi_div_two _)⟩,
    (sin_arcsin (by linarith) hx').symm,e.symm⟩

lemma scale_pos (hk : RationalScale K) (hu : K≤1) (h : Scalar L R f) (hf : ∀ z, 0≤f z) :
    Scalar L R (fun z => sin (K*arcsin (f z))) := by
  apply Scalar.of_graph
  apply (fold_good hk (h.min .one).fst (Scalar.snd _ R)).iff
  intro z
  rw [fold_saturated hk hu (le_min (hf _) zero_le_one) (min_le_right _ _)]
  rcases le_total (f z.1) 1 with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e,arcsin_eq_pi_div_two.mpr e,arcsin_one]

lemma scale_sin (hk : RationalScale K) (hu : K≤1) (h : Scalar L R f) :
    Scalar L R (fun z => sin (K*arcsin (f z))) := by
  have hs := scale_pos hk hu h.abs (fun _ => abs_nonneg _)
  apply (Scalar.branch (Scalar.zero.le h) hs hs.neg).congr
  intro z;split
  · next e => rw [abs_of_nonneg e]
  next e => rw [abs_of_neg (lt_of_not_ge e),arcsin_neg,mul_neg,sin_neg,neg_neg]

lemma scale_cos (hk : RationalScale K) (hu : K≤1) (h : Scalar L R f) :
    Scalar L R (fun z => cos (K*arcsin (f z))) := by
  refine (Scalar.one.sub ((scale_sin hk hu h).pow 2)).sqrt.congr fun z => ?_
  have hp := mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two (f z)) hk.1.le
  have hn := mul_le_mul_of_nonneg_left (neg_pi_div_two_le_arcsin (f z)) hk.1.le
  have he := mul_le_of_le_one_left (by positivity : 0≤π/2) hu
  rw [← cos_sq',Real.sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)]

end Sector

end PL01.Family.RealSigns
