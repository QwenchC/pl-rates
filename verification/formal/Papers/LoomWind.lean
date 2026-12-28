import Papers.LoomSquare
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def adjust (p : Ix N) (η : ℝ) (Z : Mat N) : Mat N :=
  fun i j => if i=p then Z i j else Z i j/η
def wind (p : Ix N) (η : ℝ) (Z : Mat N) : Mat N :=
  fun i j => -(if i=p then slopeK p else η)*Z i j/coeff N j
def other (p : Ix N) (Z : Mat N) := ∑ i∈Finset.univ.erase p,units Z i
def drag (p : Ix N) (Z : Mat N) := slopeK p*units Z p+other p Z

lemma good_adjust (h : triangular Z) (p : Ix N) (η : ℝ) : triangular (adjust p η Z) := by
  intro i j he
  exact h _ _ fun e => he (by simp [adjust,e])

lemma good_wind (h : triangular Z) (p : Ix N) (η : ℝ) : triangular (wind p η Z) := by
  intro i j he
  exact h _ _ fun e => he (by simp [wind,e])

lemma wind0 (he : q≠p) (Z : Mat N) (j) : wind p 0 Z q j=0 := by simp [wind,he]

lemma wind_center (p : Ix N) (η : ℝ) (Z : Mat N) (q) :
    wind p η Z p q= -(slopeK p)*Z p q/coeff N q := by simp [wind]

lemma debit_wind (p : Ix N) (hη : 0<η) (Z : Mat N) :
    lowerProd (adjust p η Z) (wind p η Z)= -drag p Z := by
  have he (i : Ix N) :
      firstSum i (fun j => adjust p η Z i j*wind p η Z i j) =
      -(if i=p then slopeK p else 1)*units Z i := by
    rw [units,firstSum,firstSum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j< i
    · simp only [ite_eq_left h,adjust,wind]
      by_cases hh : i=p
      · rw [ite_eq_left hh,ite_eq_left hh,ite_eq_left hh]
        ring
      rw [ite_eq_right hh,ite_eq_right hh,ite_eq_right hh]
      have := coeff_pos j
      field_simp
    simp [h]
  change (∑ i,firstSum i (fun j => adjust p η Z i j*wind p η Z i j))=_
  rw [←add_sum_erase _ _ (mem_univ p),he,ite_eq_left rfl,drag,other,neg_add,neg_mul,
    ←sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [he,ite_eq_right (mem_erase.mp hi).1,neg_one_mul]

lemma some_drag (hz : triangular Z) (he : Z≠0) (p : Ix N) :
    0<units Z p ∨ 0<other p Z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change Z i j≠0 at hj
  have hu := units_pos hj (hz i j hj).1
  by_cases hp : i=p
  · exact Or.inl (hp ▸ hu)
  exact Or.inr (sum_pos' (fun _ _ => units_nn _ _) ⟨i,mem_erase.mpr ⟨hp,mem_univ _⟩,hu⟩)

end PL01.Family.Coin.Fixed.Core.Star
