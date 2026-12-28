import Papers.ActionForm
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

def credit := ⟪B.X,B.Y⟫-debt B.sec B.jump

def outward (P : E) (D : ℝ) (z : E) :=
  D-psi B.sec z-‖Q B.sec z‖^2/2+⟪Q B.sec z,z⟫-⟪Q B.sec z,P⟫

def inbound (z : E) :=
  psi B.sec z-⟪B.Y,z⟫+⟪B.Y,Q B.sec z⟫-‖Q B.sec z‖^2/2+B.credit

lemma outward_eq (z y : E) : B.outward (B.sec.g y) (debt B.sec y) z=
    debt B.sec y-debt B.sec z-⟪Q B.sec z,B.sec.g y-B.sec.g z⟫ := by
  have h : B.sec.g z=z-Q B.sec z := by simp [Q]
  rw [outward,inner_sub_right,h,inner_sub_right,real_inner_self_eq_norm_sq]
  simp only [debt]
  ring

lemma inbound_eq (z : E) : B.inbound z=
    debt B.sec z-debt B.sec B.jump-⟪B.Y,B.sec.g z-B.X⟫ := by
  have h : B.sec.g z=z-Q B.sec z := by simp [Q]
  rw [inbound,credit,inner_sub_right,h,inner_sub_right,real_inner_comm B.X B.Y]
  simp only [debt]
  ring

lemma credit_nn' : 0≤B.credit := credit_nn B.sec B.jump
lemma inbound_nn (z : E) : 0≤B.inbound z := by rw [inbound_eq];exact interp B.sec _ _
lemma outward_nn (z y : E) : 0≤B.outward (B.sec.g y) (debt B.sec y) z := by
  rw [B.outward_eq];exact interp B.sec _ _
lemma end_nn (z : E) : 0≤B.outward 0 0 z := by
  simpa [B.sec.grad,debt_zero] using B.outward_nn z 0

structure SplitEdge (P : E) (df : ℝ) : Prop where
  valid : ∀ z, 0≤B.outward P df z

lemma direct : B.SplitEdge B.X (debt B.sec B.jump) := ⟨fun z => B.outward_nn z B.jump⟩

lemma blend {s : ℝ} (hs : s∈Icc (0:ℝ) 1) (y : E) :
    B.SplitEdge ((1-s) • B.X+s • B.sec.g y)
      ((1-s)*debt B.sec B.jump+s*debt B.sec y) := by
  constructor
  intro z
  have ha := mul_nonneg (sub_nonneg.mpr hs.2) (B.direct.valid z)
  have hb := mul_nonneg hs.1 (B.outward_nn z y)
  unfold outward at *
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [ha,hb]
end Model
end PL01.Family.PG.Action
