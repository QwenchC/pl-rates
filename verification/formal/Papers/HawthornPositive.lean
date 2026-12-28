import Papers.TrellisSource
import Papers.KeelRows
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Star.Play Finset
variable {N i j k l : ℕ} {δ x y : ℝ} {p q : Ix N} {D M : Mat N}
  {U : Block (N+1)} {s : Source (N+1)}

lemma Major.positive (h : Major M) : Positive M := by
  let R : Mat N := fun i j => if i=j then 0 else M i j
  have hr : symm R := by
    intro i j
    by_cases he : i=j
    · rw [he]
    simp only [R,ite_eq_right he,ite_eq_right (Ne.symm he),h.symmetric j i]
  have hb (i : Ix N) : debt R i < M i i := by
    have ht : debt R i = (∑ j,M i j)-M i i := by
      rw [debt,←sum_erase_eq_sub (f:=M i) (mem_univ i),
        ←add_sum_erase univ (fun j => |R i j|) (mem_univ i)]
      simp only [R,ite_true,abs_zero,zero_add]
      exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1.symm,
        abs_of_nonneg (h.nn i j)]
    linarith only [ht,h.bias i]
  rw [Positive,Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply,h.symmetric i j]
  intro v hv
  rw [star_trivial]
  change 0 < form M v v
  have he : form M v v = form R v v+∑ i,v i^2*M i i := by
    rw [form,form,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hh : act M v i=M i i*v i+act R v i := by
      rw [act,act,←add_sum_erase univ (fun j => M i j*v j) (mem_univ i),
        ←add_sum_erase univ (fun j => R i j*v j) (mem_univ i)]
      simp only [R,ite_true,zero_mul,zero_add]
      congr 1
      exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1.symm]
    rw [hh]
    ring
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hl : ∑ i,v i^2*debt R i < ∑ i,v i^2*M i i :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i).le (sq_nonneg _))
      ⟨j,mem_univ j,mul_lt_mul_of_pos_left (hb j) (sq_pos_of_ne_zero hj)⟩
  linarith only [he,hl,form_debt hr v]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
