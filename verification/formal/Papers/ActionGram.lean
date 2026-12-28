import Papers.ActionForm
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β : ℝ} {x y z : E}

namespace State
variable (U : State)

def slope (Z Q P Y : E) := U.A • Z-U.H • P-U.N • Y-U.d • Q

def change (V : State) (Z P Y : E) (ψ : ℝ) :=
  V.A*(‖Z‖^2/2) - V.H*⟪P,Z⟫ - V.N*⟪Y,Z⟫ - V.d*ψ +
  (V.H*U.r+U.H*V.r)*(‖P‖^2/2) + (V.H*U.t+U.H*V.t)*⟪P,Y⟫ +
  (V.N*U.t+U.N*V.t)*(‖Y‖^2/2)

lemma slope_sq (Z Q P Y : E) :
    ‖U.slope Z Q P Y‖^2/2 =
      gram Z Q P Y (U.A^2) (U.d^2) (U.H^2) (U.N^2)
        (-U.A*U.d) (-U.A*U.H) (-U.A*U.N) (U.d*U.H) (U.d*U.N) (U.H*U.N) := by
  unfold slope gram
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_comm]
  ring

lemma slope_dot (Z Q P Y : E) :
    ⟪U.slope Z Q P Y,Z⟫=U.A*‖Z‖^2-U.H*⟪Z,P⟫-U.N*⟪Z,Y⟫-U.d*⟪Z,Q⟫ := by
  simp only [slope,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [real_inner_comm Z P,real_inner_comm Z Y,real_inner_comm Z Q]

end State

def debit (U V : State) (R : Weights) (Z Q P Y : E) (ψ : ℝ) :=
  R.w*(‖Z‖^2/2+R.δ*(ψ-⟪Q,Z⟫)) - U.change V Z P Y ψ -
    R.u*⟪U.slope Z Q P Y,Z⟫ - R.v*(‖U.slope Z Q P Y‖^2/2) -
    U.t*R.g*⟪P,Y⟫ -
    (R.j*(ψ-⟪Y,Z⟫+⟪Y,Q⟫-‖Q‖^2/2) +
      R.g*(-ψ-‖Q‖^2/2+⟪Q,Z⟫-⟪Q,P⟫)+R.h*(-ψ-‖Q‖^2/2+⟪Q,Z⟫))

lemma Local.reduce {U V : State} {R : Weights} (L : Local U V R) (Z Q P Y : E) (ψ : ℝ) :
    debit U V R Z Q P Y ψ=energy U V R Z Q P Y := by
  rw [debit,U.slope_sq,U.slope_dot,State.change,L.density,energy]
  simp only [gram,State.zz,State.mixed,real_inner_comm]
  ring
end PL01.Family.PG.Action
