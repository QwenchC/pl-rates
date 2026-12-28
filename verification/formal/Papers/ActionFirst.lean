import Papers.ActionChart
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β : ℝ} {x y z : E}

namespace Radial

def debit0 (a b L w : ℝ) (X Y P : E) :=
  -L/2*(a*‖X‖^2-2*a*⟪X,Y⟫+b*‖Y‖^2)-w*‖P-X‖^2

def core (a b K α J M δ g df w ψ : ℝ) (X Y P Z : E) :=
  (K-M-J)*(‖Z‖^2/2)-(K*a-(J+M)*α)*⟪P,Z⟫-(α*J-K*b)*⟪Y,Z⟫-(K*δ-M)*ψ+
    (K*a-(J+M)*α)*(α/2*‖P‖^2-α*⟪P,Y⟫) - (α*J-K*b)*α*(‖Y‖^2/2) +
    debit0 a b (K*α) w X Y P - M*α^2*⟪P,Y⟫-g*df

lemma initial_identity (a b K α J M δ g df w ψ : ℝ) (X Y P Z Q : E) :
    K*(-a*⟪X,Z⟫+b*⟪Y,Z⟫+‖Z‖^2/2-δ*ψ) -
      core a b K α J M δ g df w ψ X Y P Z -
      (g*df - M*ψ - M*(‖Q‖^2/2)+M*⟪Q,Z⟫-M*α*⟪Q,P⟫) =
      M/2*‖Q-Z+α • P‖^2+
      (J/2*‖Z-α • (P-Y)‖^2 + K*a*⟪P-X,Z-α • (P-Y)⟫+
        (K*α*a/2+w)*‖P-X‖^2) := by
  unfold core debit0
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_comm]
  ring

lemma cross_nonneg {J A B : ℝ} (ha : 0<A) (hb : A^2≤2*J*B) (hc : 0<B) (x z : E) :
    0≤J/2*‖z‖^2+A*⟪x,z⟫+B*‖x‖^2 := by
  have h := sq_nonneg ‖A • z+(2*B) • x‖
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos (by positivity : 0<2*B),
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x z] at h
  apply nonneg_of_mul_nonneg_left _ hc
  linarith only [h,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖z‖)]
end Radial
end PL01.Family.PG.Action
