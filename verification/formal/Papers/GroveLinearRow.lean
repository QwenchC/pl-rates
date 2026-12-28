import Papers.GroveSlope
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Set Filter Metric
open scoped Topology
variable {B : Grid} {D : Patch B} {P : System} {s t u : ℝ}
  {M N : ℂ → ℂ} {v w : ℝ → ℝ} {e : Expr}

lemma Zone.shiftWide (S : Zone A z) : weight2 A< size A := by
  have h := Nat.mul_le_mul_right (2*A.d) S.long
  have h₀ := S.d
  unfold weight2 size lim Grid.cols
  omega
lemma shift_value (S : Zone A z) (H : Field A X.word F) (x : ℂ) :
    value A (firstRow A F) z x=dropVal A (2*A.d) F z 0 := by
  have hv : 2*A.d≤ size A-2*A.d := by have := S.shiftWide; unfold weight2 at *;omega
  have ht : A.d≤ size A-2*A.d := by omega
  have foo : value A (firstRow A F) z x=∑ i∈range A.d,(F (2*A.d+i):ℂ)*z^i := by
    rw [value,← prefix_sum S.first' (fun i => (F (2*A.d+i):ℂ)*z^i)]
    apply sum_congr rfl
    intro i hi
    unfold firstRow
    split
    next h =>
      have hp : i<2*A.d := by omega
      rw [power,Nat.mod_eq_of_lt hp,Nat.div_eq_of_lt hp,pow_zero,mul_one]
    simp
  rw [foo,dropVal,← prefix_sum ht (fun i => (F (2*A.d+i):ℂ)*z^i)]
  apply sum_congr rfl
  intro i hi
  by_cases h : i<2*A.d
  · rw [power,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,pow_zero,mul_one]
    split
    · rfl
    next ht =>
      have hm : F (2*A.d+i)=0 := by
        apply H.pad _ (by have := mem_range.mp hi;omega)
        simp [mask,below,Nat.add_mod_left,Nat.mod_eq_of_lt h,ht]
      simp [hm]
  have hd := Nat.div_pos (le_of_not_gt h) (Nat.mul_pos two_pos S.d)
  rw [ite_eq_right (by omega : ¬ i<A.d),power,zero_pow hd.ne']
  ring

lemma Disk.cast (H : Disk A z X M v) : deriv M 0=(Complex.ofReal (deriv v (0:ℝ))) := by
  have hc := (H.analytic 0 (by simp)).hasDerivAt
  have h : HasDerivAt M (deriv M 0) (↑(0:ℝ):ℂ) := by simpa using hc
  have hu : HasDerivAt (fun t : ℝ => M t) (deriv M 0) 0 := h.comp_ofReal
  have hv : HasDerivAt (fun t : ℝ => (v t:ℂ)) (Complex.ofReal (deriv v (0:ℝ))) 0 :=
    H.at_zero.differentiableAt.hasDerivAt.ofReal_comp
  apply hu.unique
  apply hv.congr_of_eventuallyEq
  filter_upwards [show {t : ℝ | |t|<1}∈𝓝 0 from isOpen_lt continuous_abs continuous_const
    |>.mem_nhds (by simp)] with t ht
  exact H.onReal _ (le_of_lt ht)
lemma Holds.derivative (S : Zone A z) (H : Holds A z X v) :
    Holds A z (slopeBox A X) (fun _ => deriv v 0) := by
  apply Holds.constant S
  intro x _ he
  obtain ⟨M,hM⟩ := H.disk he
  refine ⟨_,hM.field.first S,?_⟩
  rw [shift_value S hM.field,← hM.cast,← hM.slope S.shiftWide]
  exact middle_bound hM.delta hM.enclose

end PL01.Family.TwoQuery.Slate.Plane
