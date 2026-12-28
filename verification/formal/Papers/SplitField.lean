import Papers.BlendBounds
import Papers.Absorb
import Papers.Sandwich
/-! A coisometry splits the field into orthogonal vertical and horizontal components. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap

def residual (W : V →L[ℝ] E) : V →L[ℝ] V := ContinuousLinearMap.id ℝ V-(adjoint W).comp W

lemma residual_at (W : V →L[ℝ] E) (v : V) : residual W v=v-adjoint W (W v) := rfl

def Coiso (W : V →L[ℝ] E) := ∀ y : E, W (adjoint W y)=y

namespace Coiso
variable (A : Coiso W)
include A

lemma norm_sq (y : E) : ‖adjoint W y‖^2=‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,adjoint_inner_left,A,real_inner_self_eq_norm_sq]

lemma orth (y : E) (v : V) : ⟪adjoint W y,residual W v⟫=0 := by
  rw [adjoint_inner_left,residual_at,map_sub,A,sub_self,inner_zero_right]

lemma both (y : E) (v : V) :
    ‖adjoint W y+residual W v‖^2=‖y‖^2+‖residual W v‖^2 := by
  rw [norm_add_sq_real,A.orth,A.norm_sq,mul_zero,add_zero]

lemma split_norm (v : V) : ‖v‖^2=‖W v‖^2+‖residual W v‖^2 := by
  have hh := A.both (W v) v
  rw [show adjoint W (W v)+residual W v=v by rw [residual_at];abel] at hh
  exact hh
end Coiso

lemma residual_inner (W : V →L[ℝ] E) (u v : V) :
    ⟪residual W u,v⟫=⟪u,residual W v⟫ := by
  rw [residual_at,residual_at,inner_sub_left,inner_sub_right,adjoint_inner_left,adjoint_inner_right]

def mixVal (F J : Smooth E) (x : E) (ε : ℝ) (W : V →L[ℝ] E) (G : Gate V K) (v : V) :=
  avg F J (ε*G.f (residual W v)) (x+W v)

def mixVec (F J : Smooth E) (x : E) (ε : ℝ) (W : V →L[ℝ] E) (G : Gate V K) (v : V) :=
  adjoint W (field F J (ε*G.f (residual W v)) (x+W v))+
    residual W ((ε*gap F J (x+W v)) • G.g (residual W v))

lemma mix_inner (F J : Smooth E) (x : E) (ε : ℝ) (W : V →L[ℝ] E) (G : Gate V K) (u v : V) :
    ⟪mixVec F J x ε W G u,v-u⟫ =
    ⟪field F J (ε*G.f (residual W u)) (x+W u),(x+W v)-(x+W u)⟫ +
    ε*gap F J (x+W u)*⟪G.g (residual W u),residual W v-residual W u⟫ := by
  rw [mixVec,inner_add_left,residual_inner,real_inner_smul_left,adjoint_inner_left,
    map_sub,map_sub,add_sub_add_left_eq_sub]

end PL01.Family.Ties
