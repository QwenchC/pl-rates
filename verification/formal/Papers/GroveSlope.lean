import Papers.GroveImport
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

def firstRow (A : Grid) (F : ℕ → ℤ) (i : ℕ) := if i<A.d then F (2*A.d+i) else 0
def slopeBox (A : Grid) (X : Box) : Box :=
  let q := radix 512
  let w := X.word/(q^(2*A.d))%q^A.d
  ⟨w+radix 192*(repeatOnes 512 (size A)-repeatOnes 512 A.d),X.err,X.ok⟩

lemma Zone.shift (S : Zone A z) : 2*A.d+A.d≤ size A := by
  have h := Nat.mul_le_mul_right (2*A.d) S.long
  unfold size lim Grid.cols
  omega
lemma Field.first (H : Field A X.word F) (S : Zone A z) :
    Field A (slopeBox A X).word (firstRow A F) := by
  have hl : 2*A.d≤ size A := (Nat.le_add_right ..).trans S.shift
  have h₀ := shift_digits H.toSigned hl
  have hd := h₀.digs.mod_low (show A.d≤ size A-2*A.d by have := S.shift;omega)
  have hh (i : ℕ) (hi : i< size A) :
      -(radix 192:ℤ)≤firstRow A F i ∧ firstRow A F i<(radix 192:ℤ) := by
    unfold firstRow
    split
    next h => exact H.limits _ (by have := S.shift;omega)
    exact by decide +kernel
  have ht : evalZ 512 (size A) (firstRow A F)=evalZ 512 A.d (fun i => F (2*A.d+i)) := by
    rw [evalZ,evalZ,← prefix_sum S.first' (fun i => F (2*A.d+i)*(radix 512:ℤ)^i)]
    apply sum_congr rfl
    intro i hi
    unfold firstRow
    split <;> simp
  refine ⟨⟨by decide,?_,hh⟩,?_⟩
  · have hm : repeatOnes 512 A.d≤repeatOnes 512 (size A) := by
      unfold repeatOnes
      exact Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (radix_pos _) S.first') _)
    simp only [slopeBox,hd,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,ht]
    rw [bump_eval (by decide : 192<512) (fun i hi => (H.limits _ (by have := S.shift;omega :
      2*A.d+i< size A)).1)]
    ring
  intro i hi hm
  apply ite_eq_right
  intro he
  rw [mask,ite_eq_left (he.trans_le S.first),below,
    Nat.mod_eq_of_lt (by omega : i<2*A.d),ite_eq_left he] at hm
  contradiction

end PL01.Family.TwoQuery.Slate.Plane
