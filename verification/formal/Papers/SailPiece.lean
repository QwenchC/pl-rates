import Papers.SailWords
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {xs ys : List ι} {H : Vec ι}
variable {F : Finset ι}

def pin (F : Finset ι) (H : Vec ι) : Vec ι := fun i => if i∈F then H i else 0
def minor (w : Word F) (H : Vec ι) (i j : ι) :=
  if j∈F then if w.val.idxOf i≤w.val.idxOf j then H j else H i else 0
def piece (U : Vec ι) (w : Word F) (H : Vec ι) (i : ι) :=
  if i∈F then √(2*(∑ j,U j*minor w H i j)/total U) else 0
def branch (U : Vec ι) (w : Word F) (M : Grid ι) (δ : ℝ) (H : Vec ι) :=
  run M δ Finset.univ (launch M) (piece U w H) w.val
def finish (U : Vec ι) (F : Finset ι) (M : Grid ι) (δ : ℝ) (H : Vec ι) :=
  branch U (sorted F H) M δ H

omit [Fintype ι] in section
lemma pin_nn (hh : ∀ i∈F,0<H i) (i : ι) : 0≤pin F H i := by
  unfold pin
  split
  next h => exact (hh _ h).le
  exact le_rfl

lemma pin_order {w : Word F} (d : Decr H w.val) : Decr (pin F H) w.val := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj e
  rw [pin,pin,ite_eq_left ((w.mem _).mp (List.getElem_mem hi)),
    ite_eq_left ((w.mem _).mp (List.getElem_mem hj))]
  exact List.pairwise_iff_getElem.mp d i j hi hj e

lemma minor_eq {w : Word F} (d : Decr H w.val) (hi : i∈F) (hp : 0<H i) (j : ι) :
    minor w H i j=min (pin F H j) (pin F H i) := by
  unfold minor pin
  rw [ite_eq_left hi]
  by_cases hj : j∈F
  · rw [ite_eq_left hj,ite_eq_left hj]
    split
    next h => exact (min_eq_left (d.rank ((w.mem _).mpr hi) ((w.mem _).mpr hj) h)).symm
    next h => exact (min_eq_right (d.rank ((w.mem _).mpr hj) ((w.mem _).mpr hi) (le_of_not_ge h))).symm
  rw [ite_eq_right hj,ite_eq_right hj,min_eq_left hp.le]
end

lemma piece_eq (U : Vec ι) {w : Word F} (d : Decr H w.val) (hp : ∀ i∈F,0<H i) :
    piece U w H=duration U (pin F H) := by
  funext i
  by_cases hi : i∈F
  · simp only [piece,ite_eq_left hi,minor_eq d hi (hp _ hi),duration,clip]
  have e : pin F H i=0 := ite_eq_right hi
  simp only [piece,ite_eq_right hi,duration,clip,e,min_eq_right (pin_nn hp _),
    mul_zero,sum_const_zero,zero_div,sqrt_zero]

lemma branch_eq (hu : ∀ i,0<U i) {w : Word F}
    (d : Decr H w.val) (hp : ∀ i∈F,0<H i) (M : Grid ι) (δ : ℝ) :
    branch U w M δ H=finish U F M δ H := by
  rw [finish,branch,branch,piece_eq U d hp,piece_eq U (sorted_order F H) hp]
  exact ((pin_order d).duration hu).invariant
    ((pin_order (sorted_order F H)).duration hu) (word_perm _ _)

lemma reference (hu : ∀ i,0<U i) (hf : F≠Finset.univ)
    (hp : ∀ i∈F,0<H i) :
    (finish U F (diag U) 0 H).gap=pin F H := by
  rw [finish,branch,piece_eq U (sorted_order F H) hp]
  apply triangular hu (pin_nn hp) (pin_order (sorted_order F H)) ((sorted F H).ok hf)
  intro j hj
  exact ite_eq_right (fun h => hj (((sorted F H).mem _).mpr h))

end PL01.Family.Coin.Fixed.Core.Saddle
