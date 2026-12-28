import Papers.LoomWind
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def basic (O : Mat N) := strain (initial N) 0 O 0

lemma strain_initial (V O : Mat N) : strain (initial N) V O 0=basic O := by
  funext i j
  rw [basic,strain,strain,perturb_zero,perturb_zero,matrix_initial]
  by_cases hi : i=j
  · rw [ite_eq_left hi,ite_eq_left hi]
    congr 1
    rw [firstSum,firstSum]
    refine sum_congr rfl fun l _ => ?_
    split
    next e => simp [seed,Saddle.diag,e.ne']
    rfl
  rw [ite_eq_right hi,ite_eq_right hi]

lemma basic_diag (O : Mat N) (p : Ix N) :
    basic O p p= -firstSum p (fun j => 2*coeff N p*coeff N j*O p j) := by
  simp [basic,strain,table_initial,base]

lemma empty_diag (h : q≠p) (Z : Mat N) : basic (wind p 0 Z) q q=0 := by
  simp [basic_diag,firstSum,wind0 h]

lemma plain_off (h : q≠p) (Z : Mat N) {i : Ix N} (hi : i≠p) :
    basic (wind p 0 Z) q i=0 := by
  rcases lt_trichotomy i q with e|e|e
  · rw [basic,strain_entry e,wind0 h]
  · rw [e,empty_diag h]
  rw [basic,strain_symm _ _ _ _ q i,strain_entry e,wind0 hi]

lemma side_act (h : q≠p) (hc : coeff N p=1) (Z : Mat N) :
    act (basic (wind p 0 Z)) (coeff N) q=
      if q<p then -slopeK p*Z p q/coeff N q else 0 := by
  rw [act,sum_eq_single_of_mem p (mem_univ _)]
  · rw [basic,strain_symm _ _ _ _ q p,hc,mul_one]
    split
    next e => rw [strain_entry e,wind_center]
    next e =>
      rw [strain_symm _ _ _ _ p q,strain_entry ((le_of_not_gt e).lt_of_ne (Ne.symm h)),wind0 h]
  exact fun i _ hi => by rw [plain_off h Z hi,zero_mul]

lemma axis_act (hc : coeff N p=1) (Z : Mat N) :
    act (basic (wind p 0 Z)) (coeff N) p=slopeK p*tally Z p := by
  have hd : basic (wind p 0 Z) p p=2*slopeK p*tally Z p := by
    rw [basic_diag,hc,firstSum,tally,firstSum,←sum_neg_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [wind_center]
    split
    · have := coeff_pos j
      field_simp
    ring
  rw [act,←add_sum_erase _ _ (mem_univ p),hd,hc,mul_one]
  have h : ∑ j∈Finset.univ.erase p,basic (wind p 0 Z) p j*coeff N j=
      -(slopeK p)*tally Z p := by
    rw [tally,firstSum,mul_sum,←sum_erase_add _ _ (mem_univ p)]
    simp only [lt_self_iff_false,ite_false,mul_zero,add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hn := (mem_erase.mp hj).1
    by_cases he : j<p
    · rw [basic,strain_entry he,wind_center,div_mul_cancel₀ _ (coeff_pos j).ne',ite_eq_left he]
    rw [basic,strain_symm _ _ _ _ p j,strain_entry ((le_of_not_gt he).lt_of_ne hn.symm),
      wind0 hn,ite_eq_right he,zero_mul,mul_zero]
  rw [h]
  ring

end PL01.Family.Coin.Fixed.Core.Star
