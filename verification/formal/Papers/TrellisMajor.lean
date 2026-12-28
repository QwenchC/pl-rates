import Papers.TrellisVectors
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}
open Finset
variable {G : Grid (Fin n)} {M : Block n} {I J : Finset (Fin n)} {v w : Vec (Fin n)}

structure Major (G : Grid (Fin n)) : Prop where
  symmetric : symm G
  nn : ∀ i j, 0 ≤ G i j
  bias : ∀ i, 1+(∑ j,G i j) ≤ 2*G i i

def major (M : Block n) := allFin fun i =>
  allFin (fun j => (M i j).nn) && ((1+tally (M i)).le (2*M i i))

lemma major_ok (h : enclose M G) (hs : symm G) (hh : major M=true) : Major G := by
  refine ⟨hs,fun i j => ?_,fun i => ?_⟩
  · exact (h i j).nn (of_all (Bool.and_eq_true_iff.mp (of_all hh i)).1 j)
  exact (Cell.one.add (tally_ok (h i))).le (Cell.two.mul (h i i))
    (Bool.and_eq_true_iff.mp (of_all hh i)).2

namespace Major
variable (h : Major G)
include h

lemma control {i : Fin n} (hv : ∀ j, |v j| ≤ |v i|) :
    |v i| ≤ |act G v i| := by
  let s := univ.erase i
  have he : G i i*v i+∑ j ∈ s, G i j*v j=act G v i :=
    add_sum_erase _ (fun j => G i j*v j) (mem_univ i)
  have ha : |∑ j ∈ s, G i j*v j| ≤ ((∑ j,G i j)-G i i)*|v i| := by
    rw [←sum_erase_eq_sub (f:=G i) (mem_univ i),sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_of_nonneg (h.nn i j)]
    exact mul_le_mul_of_nonneg_left (hv j) (h.nn _ _)
  have hb := abs_sub (act G v i) (∑ j ∈ s,G i j*v j)
  rw [←he,add_sub_cancel_right,abs_mul,abs_of_nonneg (h.nn i i),he] at hb
  linarith only [hb,ha,mul_le_mul_of_nonneg_right (h.bias i) (abs_nonneg (v i))]

lemma cap (I : Finset (Fin n)) {r : ℝ} (hv : ∀ i, |(part G I).mulVec v i| ≤ r)
    (i : Fin n) : |v i| ≤ r := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => |v k|) ⟨i,mem_univ _⟩
  apply le_trans (hj i (mem_univ _))
  have hh := hv j
  rw [part_apply] at hh
  split at hh
  · exact (h.control fun l => hj l (mem_univ _)).trans hh
  exact hh

lemma regular (I : Finset (Fin n)) : Saddle.regular G I := by
  have hi : Function.Injective (part G I).mulVec := by
    intro v w he
    have hx : (part G I).mulVec (v-w)=0 := by rw [Matrix.mulVec_sub,he,sub_self]
    ext i
    have hz := h.cap I (v:=v-w) (r:=0) (by intro j; simp [hx]) i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  exact ((part G I).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero
end Major

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
