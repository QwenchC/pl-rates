import Papers.KeelAttach
import Papers.KeelSchedule
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

def tipAt (D : Mat N) (G : Ix N → E) (i : ℕ) :=
  place (absolute (lift D)) (spread G) i + spread G i

def plane (R : Schedule N) (Z : Mat N) (G : Ix N → E) (i : ℕ) :=
  -R.cost i+⟪spread G i,tipAt (R.plan Z) G i⟫

def covers (R : Schedule N) (Z : Mat N) (G : Ix N → E) (n : ℕ) : Set (E × ℝ) :=
  {w | ∃ i≤ n,w=(spread G i,plane R Z G i)}

omit [FiniteDimensional ℝ E] in section
@[simp] lemma tip_zero (D : Mat N) (G : Ix N → E) : tipAt D G 0=spread G 0 := by
  simp [tipAt,place]

lemma tip_step (D : Mat N) (G : Ix N → E) (i : ℕ) :
    tipAt D G (i+1)=tipAt D G i+place (lift D) (spread G) (i+1)+spread G (i+1) := by
  rw [tipAt,tipAt,increment]

lemma tip_mem (D : Mat N) (G : Ix N → E) (hi : i≤ n) : tipAt D G i∈entered G n := by
  apply add_mem _ (old _ hi)
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
    (old _ ((Finset.mem_range.mp hj).le.trans hi))

lemma tip_value (h : Models M G n) (hi : i≤ n) (hj : j≤ n) (D : Mat N) :
    ⟪spread G j,tipAt D G i⟫=mark (lift D) (lift M) i j := by
  induction i with
  | zero => simp [mark,h _ hj _ hi]
  | succ i ih =>
    rw [tip_step,inner_add_right,inner_add_right,ih (by omega),←h _ hj _ hi,
      place,inner_sum]
    have he : ∑ b∈Finset.range (i+1),⟪spread G j,lift D (i+1) b • spread G b⟫=
        ∑ b∈Finset.range (i+1),lift D (i+1) b*lift M j b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [real_inner_smul_right,h j hj b (by have := Finset.mem_range.mp hb;omega)]
    rw [he,mark,mark]
    conv_rhs => rw [Finset.sum_range_succ,Core.dot]
    ring

lemma region_eq (h : Models (R.mat Z) G n) (hn : n≤N) (hi : i≤ n) (hj : j≤ n) :
    -R.cost i-(plane R Z G j-⟪spread G j,tipAt (R.plan Z) G i⟫)=
      residual (lift (R.plan Z)) (lift (R.mat Z)) i j := by
  rw [plane,tip_value h hj hj,tip_value h hi hj,residual,
    ← R.debit Z (hi.trans hn),← R.debit Z (hj.trans hn),debitAt,debitAt]
  ring
end

end PL01.Family.Coin.Fixed.Core.Star.Play
