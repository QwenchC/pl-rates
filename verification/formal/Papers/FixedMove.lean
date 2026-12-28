import Family.RRobust
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

def tip (F : Smooth E) (x : E) := x + negGrad F x
def rem (F : Smooth E) (x y : E) := F.f y - F.f x + ⟪negGrad F x,y-x⟫
def Supports (F : Smooth E) := ∀ x y, 0 ≤ fee F x y

lemma fee_eq (F : Smooth E) (x y : E) :
    rem F x y = fee F y x+‖negGrad F y-negGrad F x‖^2/2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [rem,fee,credit,inner_add_right,inner_sub_left,inner_sub_right]
  rw [real_inner_comm (negGrad F x) (negGrad F y)]
  ring

lemma first_support (F : Smooth E) (x y z : E) :
    fee F z x-fee F z y = fee F y x+⟪negGrad F y-negGrad F x,tip F y-tip F z⟫ := by
  simp only [fee,tip,inner_sub_left,inner_sub_right]
  ring

lemma next_support (F : Smooth E) (x y z : E) :
    fee F y z-fee F x z = fee F y x-⟪negGrad F x-negGrad F z,tip F y-tip F x⟫ := by
  simp only [fee,tip,inner_sub_left,inner_sub_right]
  ring

lemma rem_add (F : Smooth E) (x y z : E) :
    rem F x y+rem F y z-rem F x z=⟪negGrad F y-negGrad F x,z-y⟫ := by
  simp only [rem,inner_sub_left,inner_sub_right]
  ring

lemma neg_lip (F : Smooth E) (x y : E) : ‖negGrad F x-negGrad F y‖ ≤ ‖x-y‖ := by
  rw [negGrad,negGrad,neg_sub_neg,norm_sub_rev]
  exact F.lip _ _

lemma rem_lower (h : Supports F) (x y : E) :
    ‖negGrad F y-negGrad F x‖^2/2 ≤ rem F x y := by
  rw [fee_eq]
  exact le_add_of_nonneg_left (h _ _)

end Coin.Fixed
end PL01.Family
