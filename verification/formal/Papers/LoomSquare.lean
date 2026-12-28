import Papers.LoomCentral
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def widthL (p : Ix N) := firstSum p (coeff N)
def units (V : Mat N) (p : Ix N) := firstSum p (fun j => V p j^2/coeff N j)
def tally (V : Mat N) (p : Ix N) := firstSum p (V p)
def slopeK (p : Ix N) := weight N/(1+widthL p)

lemma first_sum_nn {f : Row N} (h : ∀ j,j<p → 0≤ f j) : 0≤firstSum p f :=
  sum_nonneg fun j _ => by split;exact h j ‹_›;exact le_rfl

lemma widthL_pos (hp : 0<p.val) : 0<widthL p := by
  have he : (0 : Ix N)<p := hp
  refine sum_pos' (fun j _ => ?_) ⟨(0 : Ix N),mem_univ _,?_⟩
  · split
    · exact (coeff_pos _).le
    exact le_rfl
  rw [ite_eq_left he]
  exact coeff_pos _

lemma units_nn (V : Mat N) (p : Ix N) : 0≤units V p :=
  first_sum_nn fun _ _ => div_nonneg (sq_nonneg _) (coeff_pos _).le

lemma units_pos (h : V p q≠0) (hq : q<p) : 0<units V p := by
  refine sum_pos' (fun j _ => ?_) ⟨q,mem_univ _,?_⟩
  · split
    · exact div_nonneg (sq_nonneg _) (coeff_pos _).le
    exact le_rfl
  rw [ite_eq_left hq]
  exact div_pos (sq_pos_of_ne_zero h) (coeff_pos _)

lemma slopeK_pos (hn : 0<N) (p : Ix N) : 0< slopeK p :=
  div_pos (wt_pos hn) (add_pos_of_pos_of_nonneg one_pos
    (first_sum_nn fun _ _ => (coeff_pos _).le))

lemma cauchy (hp : 0<p.val) (V : Mat N) : tally V p^2≤widthL p*units V p := by
  let c := widthL p
  let z := tally V p
  have h₀ : 0≤firstSum p (fun j => (c*V p j-z*coeff N j)^2/coeff N j) :=
    first_sum_nn fun _ _ => div_nonneg (sq_nonneg _) (coeff_pos _).le
  have he : firstSum p (fun j => (c*V p j-z*coeff N j)^2/coeff N j)=
      c^2*units V p-2*c*z*tally V p+z^2*widthL p := by
    simp only [units,tally,widthL,firstSum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := coeff_pos j
    split
    · field_simp
      ring
    ring
  rw [he] at h₀
  unfold c z at h₀
  apply le_of_mul_le_mul_left _ (widthL_pos hp)
  linarith only [h₀]

end PL01.Family.Coin.Fixed.Core.Star
